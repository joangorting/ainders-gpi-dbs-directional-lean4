/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Defs
import DystoniaDBS.Main

/-!
# Solution

The eight exported theorems, proved in `DystoniaDBS.Main`.  All field statements concern the
quantized integer lead-field data of `DystoniaDBS.Data`.
-/

@[expose] public section

namespace DystoniaDBS

/-- Rotation and Bernstein calculus: closed forms of the angular basis at `φ = 2 arctan s`; the band
`|φ| ≤ π/9` maps into `|s| ≤ 9/50`; every field component is a quartic in `s` over `(1 + s²)²`;
Bernstein polynomials are nonnegative with sum one; and a polynomial of degree at most 8 with
nonnegative Bernstein coefficients on `[-9/50, 9/50]` is nonnegative there. -/
theorem stereographic_harmonic_and_bernstein_engine :
    (∀ s : ℝ,
      Real.cos (2 * Real.arctan s) = (1 - s ^ 2) / (1 + s ^ 2) ∧
      Real.sin (2 * Real.arctan s) = 2 * s / (1 + s ^ 2) ∧
      Real.cos (2 * (2 * Real.arctan s)) = (1 - 6 * s ^ 2 + s ^ 4) / (1 + s ^ 2) ^ 2 ∧
      Real.sin (2 * (2 * Real.arctan s)) = (4 * s - 4 * s ^ 3) / (1 + s ^ 2) ^ 2) ∧
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      |Real.tan (φ / 2)| ≤ 9 / 50 ∧ φ = 2 * Real.arctan (Real.tan (φ / 2))) ∧
    (∀ (H : List (List (List Int))) (s : ℝ) (u : Fin 8 → ℝ) (c : Fin 3),
      fieldComp H (2 * Real.arctan s) u c =
        (harmonicAmp H u 0 c * (1 + s ^ 2) ^ 2 + harmonicAmp H u 1 c * (1 - s ^ 4) +
          harmonicAmp H u 2 c * (2 * s + 2 * s ^ 3) +
          harmonicAmp H u 3 c * (1 - 6 * s ^ 2 + s ^ 4) +
          harmonicAmp H u 4 c * (4 * s - 4 * s ^ 3)) / (1 + s ^ 2) ^ 2) ∧
    (∀ (d : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∀ k, 0 ≤ bernBasis d k t) ∧ ∑ k : Fin (d + 1), bernBasis d k t = 1 ∧
      ∀ b : Fin (d + 1) → ℝ, (∀ k, 0 ≤ b k) → 0 ≤ bernEval d b t) ∧
    (∀ (p : Fin 9 → ℝ) (t : ℝ),
      ∑ k : Fin 9, p k * (9 / 50 * (2 * t - 1)) ^ k.val = bernEval 8 (bernNet8 p) t) ∧
    (∀ p : Fin 9 → ℝ, (∀ i, 0 ≤ bernNet8 p i) →
      ∀ s : ℝ, |s| ≤ 9 / 50 → 0 ≤ ∑ k : Fin 9, p k * s ^ k.val) :=
  stereographic_harmonic_and_bernstein_engine_proof

/-- Weak duality for quadratically constrained programs in any dimension, without convexity: a positive
semidefinite dual matrix bounds the objective on the feasible set and excludes any larger value.
Also, a field within `δ` of one bounded by `Esafe` is bounded by any `Eavoid ≥ Esafe + δ`. -/
theorem sdp_dual_and_perturbation_engine :
    (∀ (n k : ℕ) (Q₀ : Fin n → Fin n → ℝ) (Q : Fin k → Fin n → Fin n → ℝ) (b lam : Fin k → ℝ),
      (∀ j, 0 ≤ lam j) →
      (∀ v, 0 ≤ quadForm (fun a c => ∑ j, lam j * Q j a c - Q₀ a c) v) →
      (∀ u : Fin n → ℝ, (∀ j, quadForm (Q j) u ≤ b j) → quadForm Q₀ u ≤ ∑ j, lam j * b j) ∧
      ∀ τ : ℝ, ∑ j, lam j * b j < τ →
        ¬ ∃ u : Fin n → ℝ, (∀ j, quadForm (Q j) u ≤ b j) ∧ τ ≤ quadForm Q₀ u) ∧
    (∀ (v₀ v : Fin 3 → ℝ) (Esafe δ Eavoid : ℝ), 0 ≤ Esafe → 0 ≤ δ → Esafe + δ ≤ Eavoid →
      ∑ c, v₀ c ^ 2 ≤ Esafe ^ 2 → ∑ c, (v c - v₀ c) ^ 2 ≤ δ ^ 2 → ∑ c, v c ^ 2 ≤ Eavoid ^ 2) :=
  sdp_dual_and_perturbation_engine_proof

/-- Contact areas exceed `0.01602 cm²` (segments) and `0.06408 cm²` (rings), so at pulse width 120 µs
every current vector within the hardware limits has charge density at most 30 µC/cm² per phase.  The
three certified vectors are within the limits, and the case current balances the contact currents. -/
theorem shannon_charge_density_and_hardware_safety :
    (∀ m : Fin 8, (m.val = 0 ∨ m.val = 7 → 6408 / 100000 < contactAreaCM2 m) ∧
      (¬(m.val = 0 ∨ m.val = 7) → 1602 / 100000 < contactAreaCM2 m)) ∧
    (∀ u : Fin 8 → ℝ, FeasibleHardware u → ShannonSafe u) ∧
    (FeasibleHardware uRobCerv ∧ FeasibleHardware uRobGen ∧ FeasibleHardware uRobSeg) ∧
    (∀ u : Fin 8 → ℝ, ∑ m, u m + monopolarCaseCurrent u = 0) ∧
    (monopolarCaseCurrent uRobCerv = 41 / 100 ∧ monopolarCaseCurrent uRobGen = 99 / 100 ∧
      monopolarCaseCurrent uRobSeg = 96 / 100) :=
  shannon_charge_density_and_hardware_safety_proof

/-- For every lead rotation `|φ| ≤ π/9`, the cervical vector keeps all fourteen OAR probes at or below
145 V/m and the root-mean-square target field at or above 310 V/m.  Any field within 5 V/m of the
harmonic model at a probe stays at or below 150 V/m.  Hardware and charge-density limits hold. -/
theorem cervical_gpi_continuous_rotation_certified :
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      FeasibleOAR φ 145 uRobCerv ∧ 310 ^ 2 ≤ cervTargetAvgSq φ uRobCerv ∧
      ∀ (j : Fin 14) (E : Fin 3 → ℝ),
        ∑ c, (E c - fieldComp (cOarQ.getD j.val []) φ uRobCerv c) ^ 2 ≤ 5 ^ 2 →
          ∑ c, E c ^ 2 ≤ 150 ^ 2) ∧
    FeasibleHardware uRobCerv ∧ ShannonSafe uRobCerv :=
  cervical_gpi_continuous_rotation_certified_proof

/-- For every lead rotation `|φ| ≤ π/9`, the generalized vector keeps all fourteen OAR probes at or below
145 V/m and the root-mean-square target field at or above 744 V/m.  Any field within 5 V/m of the
harmonic model at a probe stays at or below 150 V/m.  Hardware and charge-density limits hold. -/
theorem generalized_gpi_continuous_rotation_certified :
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      FeasibleOAR φ 145 uRobGen ∧ 744 ^ 2 ≤ genTargetAvgSq φ uRobGen ∧
      ∀ (j : Fin 14) (E : Fin 3 → ℝ),
        ∑ c, (E c - fieldComp (cOarQ.getD j.val []) φ uRobGen c) ^ 2 ≤ 5 ^ 2 →
          ∑ c, E c ^ 2 ≤ 150 ^ 2) ∧
    FeasibleHardware uRobGen ∧ ShannonSafe uRobGen :=
  generalized_gpi_continuous_rotation_certified_proof

/-- For every lead rotation `|φ| ≤ π/9`, the segmental vector keeps all fourteen OAR probes at or below
145 V/m and the root-mean-square target field at or above 537 V/m.  Any field within 5 V/m of the
harmonic model at a probe stays at or below 150 V/m.  Hardware and charge-density limits hold.  By contrast, `uNomSeg` meets
the limits at `φ = 0` but exceeds 286 V/m at a probe for a rotation inside the band. -/
theorem segmental_joint_continuous_rotation_certified :
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      FeasibleOAR φ 145 uRobSeg ∧ 537 ^ 2 ≤ segTargetAvgSq φ uRobSeg ∧
      ∀ (j : Fin 14) (E : Fin 3 → ℝ),
        ∑ c, (E c - fieldComp (cOarQ.getD j.val []) φ uRobSeg c) ^ 2 ≤ 5 ^ 2 →
          ∑ c, E c ^ 2 ≤ 150 ^ 2) ∧
    (FeasibleHardware uRobSeg ∧ ShannonSafe uRobSeg) ∧
    (FeasibleHardware uNomSeg ∧ FeasibleOAR 0 150 uNomSeg ∧
      |-(2 * Real.arctan (176 / 1000))| ≤ Real.pi / 9 ∧
      286 ^ 2 < oarFieldSq ⟨3, by decide⟩ (-(2 * Real.arctan (176 / 1000))) uNomSeg) :=
  segmental_joint_continuous_rotation_certified_proof

/-- Global ceilings at `φ = 0`: bounds on the mean squared target field over all omnidirectional and over
all directional current vectors within the 150 V/m OAR limit and the hardware limits.  At every
rotation in the band, each certified vector exceeds every such omnidirectional vector at `φ = 0`.
The directional ceilings are upper bounds; attainment is not claimed. -/
theorem global_optimality_and_strict_directional_separation :
    (∀ w : Fin 8 → ℝ, IsOmnidirectional w → FeasibleHardware w → FeasibleOAR 0 150 w →
      cervTargetAvgSq 0 w ≤ 282330000 / 10000 ∧
      ∀ φ : ℝ, |φ| ≤ Real.pi / 9 → cervTargetAvgSq 0 w < cervTargetAvgSq φ uRobCerv) ∧
    (∀ w : Fin 8 → ℝ, IsOmnidirectional w → FeasibleHardware w → FeasibleOAR 0 150 w →
      genTargetAvgSq 0 w ≤ 403650000 / 10000 ∧
      ∀ φ : ℝ, |φ| ≤ Real.pi / 9 → genTargetAvgSq 0 w < genTargetAvgSq φ uRobGen) ∧
    (∀ w : Fin 8 → ℝ, IsOmnidirectional w → FeasibleHardware w → FeasibleOAR 0 150 w →
      segTargetAvgSq 0 w ≤ 332775000 / 10000 ∧
      ∀ φ : ℝ, |φ| ≤ Real.pi / 9 → segTargetAvgSq 0 w < segTargetAvgSq φ uRobSeg) ∧
    (∀ w : Fin 8 → ℝ, FeasibleHardware w → FeasibleOAR 0 150 w →
      cervTargetAvgSq 0 w ≤ 3002640352 / 10000 ∧
      genTargetAvgSq 0 w ≤ 14018958376 / 10000 ∧
      segTargetAvgSq 0 w ≤ 7931432264 / 10000) :=
  global_optimality_and_strict_directional_separation_proof

/-- For placement P4, every current vector within the 150 V/m OAR limit and the hardware limits has mean
squared target field at most `1390.5 (V/m)²`, about `(37.29 V/m)²`.  Hence none reaches a
12-voxel spatial RMS target field of 38 V/m, and in particular none reaches 150 V/m. -/
theorem malpositioned_lead_infeasibility_certified :
    (∀ u : Fin 8 → ℝ, FeasibleP4 150 u → p4SegTargetAvgSq u ≤ 13905000 / 10000) ∧
    (¬ ∃ u : Fin 8 → ℝ, FeasibleP4 150 u ∧ 38 ^ 2 ≤ p4SegTargetAvgSq u) ∧
    (¬ ∃ u : Fin 8 → ℝ, FeasibleP4 150 u ∧ 150 ^ 2 ≤ p4SegTargetAvgSq u) :=
  malpositioned_lead_infeasibility_certified_proof

end DystoniaDBS
