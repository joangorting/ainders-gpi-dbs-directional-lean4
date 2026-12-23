/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Data
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Fin.VecNotation

/-!
# DystoniaDBS.Defs

Statement-level definitions: decoding of the integer data, the rotation-dependent lead field,
target averages and organ-at-risk (OAR) constraints, the malpositioned placement P4, contact
geometry with charge density per phase, Bernstein polynomials, and quadratic forms.

Units: currents in mA, fields in V/m, angles in radians, charge densities in µC/cm² per phase.
-/

@[expose] public section

namespace DystoniaDBS

/-! ### 1. Currents and hardware limits -/

/-- Entry `m` of an integer list, divided by `scale`. -/
noncomputable def vecOfListInt (xs : List Int) (scale : ℝ) (m : Fin 8) : ℝ :=
  ((xs.getD m.val 0 : Int) : ℝ) / scale

/-- Certified cervical current vector (mA). -/
noncomputable def uRobCerv : Fin 8 → ℝ := vecOfListInt uRobCervInt D_U
/-- Certified generalized current vector (mA). -/
noncomputable def uRobGen : Fin 8 → ℝ := vecOfListInt uRobGenInt D_U
/-- Certified segmental current vector (mA). -/
noncomputable def uRobSeg : Fin 8 → ℝ := vecOfListInt uRobSegInt D_U
/-- Segmental vector tuned at `φ = 0` only (mA). -/
noncomputable def uNomSeg : Fin 8 → ℝ := vecOfListInt uNomSegInt D_U

/-- Per-contact current limit: 8 mA for the rings `0, 7`, 4 mA for the segments `1, ..., 6`. -/
noncomputable def iCap (m : Fin 8) : ℝ := (I_CAP_INT.getD m.val 0 : ℝ)

/-- Every contact current is within its limit. -/
def FeasibleHardware (u : Fin 8 → ℝ) : Prop := ∀ m : Fin 8, |u m| ≤ iCap m

/-- The three segments of each segmented level carry equal current. -/
def IsOmnidirectional (u : Fin 8 → ℝ) : Prop := u 1 = u 2 ∧ u 2 = u 3 ∧ u 4 = u 5 ∧ u 5 = u 6

/-! ### 2. Rotation-dependent lead field -/

/-- Angular basis `1, cos φ, sin φ, cos 2φ, sin 2φ`. -/
noncomputable def harmonicBasis (φ : ℝ) : Fin 5 → ℝ :=
  ![1, Real.cos φ, Real.sin φ, Real.cos (2 * φ), Real.sin (2 * φ)]

/-- Current-weighted coefficient of harmonic `h`, field axis `c` (V/m). -/
noncomputable def harmonicAmp (H : List (List (List Int))) (u : Fin 8 → ℝ) (h : Fin 5)
    (c : Fin 3) : ℝ :=
  ∑ m : Fin 8, ((((H.getD h.val []).getD c.val []).getD m.val 0 : Int) : ℝ) / D_COEFF * u m

/-- Field component `c` at lead rotation `φ`. -/
noncomputable def fieldComp (H : List (List (List Int))) (φ : ℝ) (u : Fin 8 → ℝ) (c : Fin 3) : ℝ :=
  ∑ h : Fin 5, harmonicBasis φ h * harmonicAmp H u h c

/-- Squared field magnitude at lead rotation `φ`. -/
noncomputable def fieldSq (H : List (List (List Int))) (φ : ℝ) (u : Fin 8 → ℝ) : ℝ :=
  ∑ c : Fin 3, (fieldComp H φ u c) ^ 2

/-- Squared field at OAR probe `j`. -/
noncomputable def oarFieldSq (j : Fin 14) (φ : ℝ) (u : Fin 8 → ℝ) : ℝ :=
  fieldSq (cOarQ.getD j.val []) φ u

/-- Squared field at target point `i`. -/
noncomputable def tgtFieldSq (i : Fin 12) (φ : ℝ) (u : Fin 8 → ℝ) : ℝ :=
  fieldSq (cTgtQ.getD i.val []) φ u

/-- Mean squared field over the six cervical targets. -/
noncomputable def cervTargetAvgSq (φ : ℝ) (u : Fin 8 → ℝ) : ℝ :=
  (∑ i : Fin 6, tgtFieldSq (Fin.castAdd 6 i) φ u) / 6

/-- Mean squared field over the six generalized targets. -/
noncomputable def genTargetAvgSq (φ : ℝ) (u : Fin 8 → ℝ) : ℝ :=
  (∑ i : Fin 6, tgtFieldSq (Fin.addNat i 6) φ u) / 6

/-- Mean squared field over all twelve targets. -/
noncomputable def segTargetAvgSq (φ : ℝ) (u : Fin 8 → ℝ) : ℝ :=
  (∑ i : Fin 12, tgtFieldSq i φ u) / 12

/-- All fourteen OAR probes are at or below `E_lim` at rotation `φ`. -/
def FeasibleOAR (φ : ℝ) (E_lim : ℝ) (u : Fin 8 → ℝ) : Prop :=
  ∀ j : Fin 14, oarFieldSq j φ u ≤ E_lim ^ 2

/-! ### 3. Malpositioned placement P4 -/

/-- Field component `c` for a static `3 × 8` lead-field matrix. -/
noncomputable def staticComp (L : List (List Int)) (u : Fin 8 → ℝ) (c : Fin 3) : ℝ :=
  ∑ m : Fin 8, (((L.getD c.val []).getD m.val 0 : Int) : ℝ) / D_COEFF * u m

/-- Squared field at OAR probe `j`, placement P4. -/
noncomputable def p4OarFieldSq (j : Fin 14) (u : Fin 8 → ℝ) : ℝ :=
  ∑ c : Fin 3, (staticComp (lOarP4Int.getD j.val []) u c) ^ 2

/-- Mean squared field over all twelve targets, placement P4. -/
noncomputable def p4SegTargetAvgSq (u : Fin 8 → ℝ) : ℝ :=
  (∑ i : Fin 12, ∑ c : Fin 3, (staticComp (lTgtP4Int.getD i.val []) u c) ^ 2) / 12

/-- OAR and hardware constraints for placement P4.  Probe `6` has a zero lead-field row (shaft-penetrated) in
the data, so their constraints hold for every `u`. -/
def FeasibleP4 (E_lim : ℝ) (u : Fin 8 → ℝ) : Prop :=
  (∀ j : Fin 14, p4OarFieldSq j u ≤ E_lim ^ 2) ∧ FeasibleHardware u

/-! ### 4. Contact geometry and charge density -/

/-- Lead radius (mm). -/
noncomputable def leadRadiusMM : ℝ := 68 / 100
/-- Contact length (mm). -/
noncomputable def contactLengthMM : ℝ := 3 / 2
/-- Pulse width (µs). -/
noncomputable def pulseWidthUs : ℝ := 120

/-- Contact arc: full circle for rings, 90 degrees for segments. -/
noncomputable def contactArcRad (m : Fin 8) : ℝ :=
  if m.val = 0 ∨ m.val = 7 then 2 * Real.pi else Real.pi / 2

/-- Cylindrical contact surface area (cm²). -/
noncomputable def contactAreaCM2 (m : Fin 8) : ℝ :=
  leadRadiusMM * contactArcRad m * contactLengthMM / 100

/-- Charge density per phase (µC/cm²). -/
noncomputable def chargeDensityUCPerCM2 (u : Fin 8 → ℝ) (m : Fin 8) : ℝ :=
  (|u m| * (pulseWidthUs / 1000)) / contactAreaCM2 m

/-- Charge density at most 30 µC/cm² per phase on every contact.  This is the fixed density limit,
not the charge-dependent Shannon relation `log D = k - log Q`. -/
def ShannonSafe (u : Fin 8 → ℝ) : Prop := ∀ m : Fin 8, chargeDensityUCPerCM2 u m ≤ 30

/-- Return current through the case. -/
noncomputable def monopolarCaseCurrent (u : Fin 8 → ℝ) : ℝ := -(∑ m : Fin 8, u m)

/-! ### 5. Bernstein polynomials and quadratic forms -/

/-- Bernstein basis polynomial `C(d,k) t^k (1-t)^(d-k)`. -/
noncomputable def bernBasis (d k : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose d k : ℝ) * t ^ k * (1 - t) ^ (d - k)

/-- Polynomial with Bernstein coefficients `b`. -/
noncomputable def bernEval (d : ℕ) (b : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), b k * bernBasis d k t

/-- Coefficient of `x^i y^(8-i)` in `(x - y)^k (x + y)^(8-k)`. -/
def krawtchouk8 (i k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i + 1),
    (-1) ^ (k - j) * (Nat.choose k j : ℤ) * (Nat.choose (8 - k) (i - j) : ℤ)

/-- Bernstein coefficients on `[-9/50, 9/50]` of the polynomial with power coefficients `p`. -/
noncomputable def bernNet8 (p : Fin 9 → ℝ) (i : Fin (8 + 1)) : ℝ :=
  (∑ k : Fin 9, p k * (9 / 50) ^ k.val * (krawtchouk8 i.val k.val : ℝ)) / (Nat.choose 8 i.val : ℝ)

/-- Quadratic form `∑ i j, Q i j * v i * v j`. -/
noncomputable def quadForm {n : ℕ} (Q : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * v i * v j

end DystoniaDBS
