/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DystoniaDBS.Cert.Sound

Certificate checks built from the lead-field data, and what a passing check implies over `ℝ`.
-/

@[expose] public section

namespace DystoniaDBS

lemma sum_map_range (f : ℕ → ℝ) : ∀ n : ℕ, ((List.range n).map f).sum = ∑ i : Fin n, f i.val
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n, Fin.sum_univ_castSucc]
    simp

/-! ### Rotation checks -/

/-- Target tensors `off, ..., off + n - 1`. -/
def tgtTensors (off n : Nat) : List (List (List (List Int))) :=
  (List.range n).map fun i => cTgtQ.getD (Nat.add i off) []

theorem tgt_floor {off n B : Nat} {u : List Int} (hu : u.length ≤ 8)
    (h : checkLower (tgtTensors off n) u B = true) {s : ℝ} (hs : |s| ≤ 9 / 50) :
    (n : ℝ) * (B : ℝ) ^ 2 ≤ ∑ i : Fin n,
      fieldSq (cTgtQ.getD (i.val + off) []) (2 * Real.arctan s) (vecOfListInt u D_U) := by
  have h1 := checkLower_sound hu h hs
  rw [tgtTensors, List.map_map, List.length_map, List.length_range] at h1
  rw [← sum_map_range fun i =>
    fieldSq (cTgtQ.getD (i + off) []) (2 * Real.arctan s) (vecOfListInt u D_U)]
  exact h1

/-- Check `|E|² ≤ B²` at `φ = 0`. -/
def checkAtZero (H : List (List (List Int))) (u : List Int) (B : Nat) : Bool :=
  match fieldSqPoly H u with
  | .p a :: _ => Nat.ble a (Nat.mul (Nat.mul B B) 100000000)
  | _ => false

theorem checkAtZero_sound {H : List (List (List Int))} {u : List Int} {B : Nat} (hu : u.length ≤ 8)
    (h : checkAtZero H u B = true) : fieldSq H 0 (vecOfListInt u D_U) ≤ (B : ℝ) ^ 2 := by
  have h1 := fieldSqPoly_eval H u hu 0
  rw [Real.arctan_zero, mul_zero] at h1
  unfold checkAtZero at h
  split at h
  · rename_i a _ heq
    rw [heq] at h1
    have h2 : (a : ℝ) ≤ ((B * B * 100000000 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.ble_eq.mp h)
    have hD : (D_U : ℝ) = 100 := by norm_num [D_U]
    simp only [evalS, SNat.toReal, D_COEFF, hD] at h1
    push_cast at h1 h2
    rw [hD]
    nlinarith
  · exact absurd h (by simp)

/-! ### Dual checks -/

/-- Lead-field row of component `c` at `φ = 0`, point `j`. -/
def phase0Row (H : List (List (List (List Int)))) (j c : Nat) : List SNat :=
  (List.range 8).map fun m =>
    ((SNat.ofInt ((((H.getD j []).getD 0 []).getD c []).getD m 0)).add
      (SNat.ofInt ((((H.getD j []).getD 1 []).getD c []).getD m 0))).add
      (SNat.ofInt ((((H.getD j []).getD 3 []).getD c []).getD m 0))

/-- Static lead-field row of component `c`, point `j`. -/
def staticRow (L : List (List (List Int))) (j c : Nat) : List SNat :=
  (List.range 8).map fun m => SNat.ofInt (((L.getD j []).getD c []).getD m 0)

/-- Unit row `m`. -/
def unitRow (m : Nat) : List SNat :=
  (List.range 8).map fun k => if Nat.beq k m then .p 1 else .p 0

/-- Restriction of a row to omnidirectional currents, coordinates `(u₀/3, u₁, u₄, u₇/3)`. -/
def omniT (r : List SNat) : List SNat :=
  [(SNat.p 3).mul (getS r 0), ((getS r 1).add (getS r 2)).add (getS r 3),
   ((getS r 4).add (getS r 5)).add (getS r 6), (SNat.p 3).mul (getS r 7)]

/-- Weighted rows of the constraint side of the dual matrix. -/
def conRows (T : List SNat → List SNat) (N : Nat) (oar : Nat → Nat → List SNat)
    (lam mu : List Nat) : List (Nat × List SNat) :=
  ((List.range 14).flatMap fun j => (List.range 3).map fun c =>
    (Nat.mul N (lam.getD j 0), T (oar j c))) ++
  (List.range 8).map fun m => (Nat.mul (Nat.mul N 10000) (mu.getD m 0), T (unitRow m))

/-- Rows of the target quadratic form. -/
def tgtRows (T : List SNat → List SNat) (off N : Nat) (tgt : Nat → Nat → List SNat) :
    List (Nat × List SNat) :=
  (List.range N).flatMap fun i => (List.range 3).map fun c => (1, T (tgt (Nat.add i off) c))

/-- Check that the dual matrix with multipliers `lam / D_DUAL`, `mu / D_DUAL` is positive
semidefinite. -/
def sdpCheck (d : Nat) (T : List SNat → List SNat) (off N : Nat)
    (oar tgt : Nat → Nat → List SNat) (lam mu : List Nat) (R : List (List Int)) : Bool :=
  checkDual d S_CHOL D_DUAL (conRows T N oar lam mu) (tgtRows T off N tgt) R

lemma rowsSq_append (n : ℕ) (v : Fin n → ℝ) (a b : List (Nat × List SNat)) :
    rowsSq n v (a ++ b) = rowsSq n v a + rowsSq n v b := by
  simp [rowsSq]

lemma rowsSq_map_range (n k : ℕ) (v : Fin n → ℝ) (f : ℕ → Nat × List SNat) :
    rowsSq n v ((List.range k).map f) = ∑ i : Fin k, ((f i.val).1 : ℝ) * rowDot n (f i.val).2 v ^ 2 := by
  rw [rowsSq, List.map_map, ← sum_map_range fun i => ((f i).1 : ℝ) * rowDot n (f i).2 v ^ 2]
  rfl

lemma rowsSq_flatMap_range (n : ℕ) (v : Fin n → ℝ) (f : ℕ → List (Nat × List SNat)) : ∀ k : ℕ,
    rowsSq n v ((List.range k).flatMap f) = ∑ i : Fin k, rowsSq n v (f i.val)
  | 0 => by simp [rowsSq]
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, rowsSq_append, rowsSq_flatMap_range n v f k,
      Fin.sum_univ_castSucc]
    simp

lemma getSNatR_map_range (f : ℕ → SNat) (n : ℕ) (k : Fin n) :
    getSNatR ((List.range n).map f) k.val = (f k.val).toReal := by
  simp [getSNatR]

lemma rowDot_unitRow (u : Fin 8 → ℝ) (m : Fin 8) : rowDot 8 (unitRow m.val) u = u m := by
  unfold rowDot unitRow
  simp only [getSNatR_map_range]
  rw [Finset.sum_eq_single m]
  · simp [SNat.toReal]
  · intro k _ hk
    have : ¬ (Nat.beq k.val m.val = true) := fun h => hk (Fin.ext (Nat.beq_eq.mp h))
    simp only [this]
    simp [SNat.toReal]
  · simp

lemma rowDot_phase0 (H : List (List (List (List Int)))) (j : ℕ) (c : Fin 3) (u : Fin 8 → ℝ) :
    rowDot 8 (phase0Row H j c.val) u = 100 * fieldComp (H.getD j []) 0 u c := by
  have h : fieldComp (H.getD j []) 0 u c =
      harmonicAmp (H.getD j []) u 0 c + harmonicAmp (H.getD j []) u 1 c +
        harmonicAmp (H.getD j []) u 3 c := by
    simp only [fieldComp, harmonicBasis, Fin.sum_univ_five]
    simp
  rw [h]
  simp only [harmonicAmp, rowDot, phase0Row, getSNatR_map_range, SNat.toReal_add,
    SNat.toReal_ofInt, D_COEFF, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.val_zero, Fin.val_one, show (3 : Fin 5).val = 3 from rfl]
  push_cast
  ring

lemma rowDot_static (L : List (List (List Int))) (j : ℕ) (c : Fin 3) (u : Fin 8 → ℝ) :
    rowDot 8 (staticRow L j c.val) u = 100 * staticComp (L.getD j []) u c := by
  simp only [staticComp, rowDot, staticRow, getSNatR_map_range, SNat.toReal_ofInt, D_COEFF,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

lemma rowDot_omniT {u : Fin 8 → ℝ} (hu : IsOmnidirectional u) (r : List SNat) :
    rowDot 4 (omniT r) ![u 0 / 3, u 1, u 4, u 7 / 3] = rowDot 8 r u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have e : rowDot 4 (omniT r) ![u 0 / 3, u 1, u 4, u 7 / 3] =
      3 * getSNatR r 0 * (u 0 / 3) + (getSNatR r 1 + getSNatR r 2 + getSNatR r 3) * u 1 +
        (getSNatR r 4 + getSNatR r 5 + getSNatR r 6) * u 4 + 3 * getSNatR r 7 * (u 7 / 3) := by
    simp only [rowDot, Fin.sum_univ_four, omniT]
    simp [getSNatR, getS_toReal]
    simp [SNat.toReal]
  have e' : rowDot 8 r u = getSNatR r 0 * u 0 + getSNatR r 1 * u 1 + getSNatR r 2 * u 2 +
      getSNatR r 3 * u 3 + getSNatR r 4 * u 4 + getSNatR r 5 * u 5 + getSNatR r 6 * u 6 +
      getSNatR r 7 * u 7 := by
    rw [rowDot, Fin.sum_univ_eight]
    rfl
  rw [e, e', ← h4, ← h3, ← h2, ← h1]
  ring

/-- A passing dual check bounds the mean squared target field by `gam / D_DUAL` on the set where all
probes satisfy `|E| ≤ 150` and all currents satisfy the hardware limits. -/
theorem sdp_bound {d off N : ℕ} {T : List SNat → List SNat} {oar tgt : Nat → Nat → List SNat}
    {lam mu : List Nat} {R : List (List Int)} {gam : ℕ} (hN : 0 < N)
    (h : sdpCheck d T off N oar tgt lam mu R = true)
    (hgam : ∑ j : Fin 14, lam.getD j.val 0 * 22500 +
      ∑ m : Fin 8, mu.getD m.val 0 * (I_CAP_INT.getD m.val 0) ^ 2 = gam)
    (u : Fin 8 → ℝ) (v : Fin d → ℝ) (hT : ∀ r, rowDot d (T r) v = rowDot 8 r u)
    (O G : ℕ → Fin 3 → ℝ)
    (hO : ∀ j (c : Fin 3), rowDot 8 (oar j c.val) u = 100 * O j c)
    (hG : ∀ i (c : Fin 3), rowDot 8 (tgt i c.val) u = 100 * G i c)
    (hoar : ∀ j : Fin 14, ∑ c, O j.val c ^ 2 ≤ (150 : ℝ) ^ 2) (hhw : FeasibleHardware u) :
    (∑ i : Fin N, ∑ c, G (i.val + off) c ^ 2) / N ≤ (gam : ℝ) / D_DUAL := by
  have hq := checkDual_sound h v
  have hcon : rowsSq d v (conRows T N oar lam mu) = 10000 * N *
      (∑ j : Fin 14, (lam.getD j.val 0 : ℝ) * ∑ c, O j.val c ^ 2 +
        ∑ m : Fin 8, (mu.getD m.val 0 : ℝ) * u m ^ 2) := by
    rw [conRows, rowsSq_append, rowsSq_flatMap_range, rowsSq_map_range, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [rowsSq_map_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hT, hO]
      simp only [Nat.mul_eq, Nat.cast_mul]
      ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [hT, rowDot_unitRow]
      simp only [Nat.mul_eq, Nat.cast_mul]
      push_cast
      ring
  have htgt : rowsSq d v (tgtRows T off N tgt) =
      10000 * ∑ i : Fin N, ∑ c, G (i.val + off) c ^ 2 := by
    rw [tgtRows, rowsSq_flatMap_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowsSq_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hT, hG]
    simp only [Nat.add_eq, Nat.cast_one]
    ring
  rw [hcon, htgt] at hq
  have h1 : ∑ j : Fin 14, (lam.getD j.val 0 : ℝ) * ∑ c, O j.val c ^ 2 ≤
      ∑ j : Fin 14, (lam.getD j.val 0 : ℝ) * 22500 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((hoar j).trans (by norm_num)) (Nat.cast_nonneg _)
  have h2 : ∑ m : Fin 8, (mu.getD m.val 0 : ℝ) * u m ^ 2 ≤
      ∑ m : Fin 8, (mu.getD m.val 0 : ℝ) * (I_CAP_INT.getD m.val 0 : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hhw m) 2
  have h3 : ∑ j : Fin 14, (lam.getD j.val 0 : ℝ) * 22500 +
      ∑ m : Fin 8, (mu.getD m.val 0 : ℝ) * (I_CAP_INT.getD m.val 0 : ℝ) ^ 2 = gam := by
    rw [← hgam]
    push_cast
    rfl
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hD : (D_DUAL : ℝ) = 10000 := by norm_num [D_DUAL]
  rw [hD] at hq ⊢
  rw [div_le_div_iff₀ hNr (by norm_num)]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hNr.le
  rw [h3] at h4
  nlinarith

end DystoniaDBS
