/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.CholeskyNat
import DystoniaDBS.HalfAngle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DystoniaDBS.Bernstein

Bernstein polynomials on `[0, 1]`, a degree-8 nonnegativity check on `[-9/50, 9/50]` in `Nat`
arithmetic, and the integer polynomial in `s` equal to the cleared squared field at `φ = 2 arctan s`.
-/

@[expose] public section

namespace DystoniaDBS

open scoped BigOperators

/-! ### Bernstein basis -/

theorem bernBasis_nonneg (d k : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bernBasis d k t := by
  have : 0 ≤ 1 - t := by linarith
  unfold bernBasis; positivity

theorem bernBasis_sum_fin (d : ℕ) (t : ℝ) : ∑ k : Fin (d + 1), bernBasis d k t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => bernBasis d k t)]
  have h := add_pow t (1 - t) d
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bernBasis; ring

theorem bernEval_nonneg_of_coeffs_nonneg (d : ℕ) (b : Fin (d + 1) → ℝ) (hb : ∀ k, 0 ≤ b k)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bernEval d b t :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (bernBasis_nonneg d k h0 h1)

/-! ### Power basis to Bernstein basis, degree 8 -/

private def krTab : List (List Int) := [
  [1, -1, 1, -1, 1, -1, 1, -1, 1],
  [8, -6, 4, -2, 0, 2, -4, 6, -8],
  [28, -14, 4, 2, -4, 2, 4, -14, 28],
  [56, -14, -4, 6, 0, -6, 4, 14, -56],
  [70, 0, -10, 0, 6, 0, -10, 0, 70],
  [56, 14, -4, -6, 0, 6, 4, -14, -56],
  [28, 14, 4, -2, -4, -2, 4, 14, 28],
  [8, 6, 4, 2, 0, -2, -4, -6, -8],
  [1, 1, 1, 1, 1, 1, 1, 1, 1]
]

private theorem krTab_eq : ∀ i k : Fin 9,
    krawtchouk8 i.val k.val = (krTab.getD i.val []).getD k.val 0 := by
  decide +kernel

private theorem krawtchouk_gen (k : Fin 9) (t : ℝ) :
    ∑ i : Fin 9, (krawtchouk8 i.val k.val : ℝ) * (t ^ i.val * (1 - t) ^ (8 - i.val)) =
      (2 * t - 1) ^ k.val := by
  simp only [krTab_eq]
  fin_cases k <;> simp [krTab, Fin.sum_univ_succ] <;> ring

/-- Conversion on `[-9/50, 9/50]`, with `s = (9/50)(2t - 1)`. -/
theorem power_eq_bernEval (p : Fin 9 → ℝ) (t : ℝ) :
    ∑ k : Fin 9, p k * (9 / 50 * (2 * t - 1)) ^ k.val = bernEval 8 (bernNet8 p) t := by
  have h1 : bernEval 8 (bernNet8 p) t = ∑ i : Fin 9, ∑ k : Fin 9,
      p k * (9 / 50) ^ k.val *
        ((krawtchouk8 i.val k.val : ℝ) * (t ^ i.val * (1 - t) ^ (8 - i.val))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (Nat.choose 8 i.val : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    calc bernNet8 p i * bernBasis 8 i.val t
        = (∑ k : Fin 9, p k * (9 / 50) ^ k.val * (krawtchouk8 i.val k.val : ℝ)) *
            (t ^ i.val * (1 - t) ^ (8 - i.val)) := by
          unfold bernNet8 bernBasis; field_simp
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, krawtchouk_gen, mul_pow]
  ring

/-- Entry `(i, k)` is `9^k 50^(8-k)` times `krawtchouk8 i k`. -/
def bernTab : List (List SNat) := [
  [.p 39062500000000, .m 7031250000000, .p 1265625000000, .m 227812500000, .p 41006250000, .m 7381125000, .p 1328602500, .m 239148450, .p 43046721],
  [.p 312500000000000, .m 42187500000000, .p 5062500000000, .m 455625000000, .p 0, .p 14762250000, .m 5314410000, .p 1434890700, .m 344373768],
  [.p 1093750000000000, .m 98437500000000, .p 5062500000000, .p 455625000000, .m 164025000000, .p 14762250000, .p 5314410000, .m 3348078300, .p 1205308188],
  [.p 2187500000000000, .m 98437500000000, .m 5062500000000, .p 1366875000000, .p 0, .m 44286750000, .p 5314410000, .p 3348078300, .m 2410616376],
  [.p 2734375000000000, .p 0, .m 12656250000000, .p 0, .p 246037500000, .p 0, .m 13286025000, .p 0, .p 3013270470],
  [.p 2187500000000000, .p 98437500000000, .m 5062500000000, .m 1366875000000, .p 0, .p 44286750000, .p 5314410000, .m 3348078300, .m 2410616376],
  [.p 1093750000000000, .p 98437500000000, .p 5062500000000, .m 455625000000, .m 164025000000, .m 14762250000, .p 5314410000, .p 3348078300, .p 1205308188],
  [.p 312500000000000, .p 42187500000000, .p 5062500000000, .p 455625000000, .p 0, .m 14762250000, .m 5314410000, .m 1434890700, .m 344373768],
  [.p 39062500000000, .p 7031250000000, .p 1265625000000, .p 227812500000, .p 41006250000, .p 7381125000, .p 1328602500, .p 239148450, .p 43046721]
]

private theorem bernTab_eq : ∀ i k : Fin 9,
    (getS (bernTab.getD i.val []) k.val).toInt =
      9 ^ k.val * 50 ^ (8 - k.val) * krawtchouk8 i.val k.val := by
  decide +kernel

private theorem bernTab_len : ∀ i : Fin 9, (bernTab.getD i.val []).length ≤ 9 := by
  decide +kernel

/-- Sign check of the nine Bernstein coefficients, scaled by `50^8 C(8, i)`. -/
def checkDeg8S (p : List SNat) : Bool :=
  bernTab.all fun row =>
    let r := dotSNat row p 0 0
    Nat.ble r.2 r.1

/-- The same check for `Int` coefficients. -/
def checkDeg8BernsteinSNat (p : List Int) : Bool := checkDeg8S (p.map SNat.ofInt)

lemma getSNatR_map_ofInt (p : List Int) (k : ℕ) :
    getSNatR (p.map SNat.ofInt) k = ((p.getD k 0 : Int) : ℝ) := by
  unfold getSNatR
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases p[k]? <;> simp

theorem checkDeg8S_sound {p : List SNat} (h : checkDeg8S p = true) {s : ℝ} (hs : |s| ≤ 9 / 50) :
    0 ≤ ∑ k : Fin 9, getSNatR p k.val * s ^ k.val := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have hst : s = 9 / 50 * (2 * ((s * (50 / 9) + 1) / 2) - 1) := by ring
  have hconv := power_eq_bernEval (fun k => getSNatR p k.val) ((s * (50 / 9) + 1) / 2)
  rw [← hst] at hconv
  rw [hconv]
  refine bernEval_nonneg_of_coeffs_nonneg 8 _ (fun i => ?_) (by linarith) (by linarith)
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have hrow : 0 ≤ dotReal (bernTab.getD i.val []) p := by
    have hmem : bernTab.getD i.val [] ∈ bernTab := by
      have hi : i.val < bernTab.length := i.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have h1 := List.all_eq_true.mp h _ hmem
    have h2 := dotSNat_spec (bernTab.getD i.val []) p 0 0
    have h3 : ((dotSNat (bernTab.getD i.val []) p 0 0).2 : ℝ) ≤
        ((dotSNat (bernTab.getD i.val []) p 0 0).1 : ℝ) := Nat.cast_le.mpr (Nat.ble_eq.mp h1)
    simp only [Nat.cast_zero, sub_self, zero_add] at h2
    linarith
  rw [dotReal_eq_sum_fin _ _ 9 (bernTab_len i)] at hrow
  have hscale : ∑ k : Fin 9, getSNatR (bernTab.getD i.val []) k.val * getSNatR p k.val =
      50 ^ 8 * ∑ k : Fin 9, getSNatR p k.val * (9 / 50) ^ k.val * (krawtchouk8 i.val k.val : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := bernTab_eq i k
    have hpow : (50 : ℝ) ^ 8 * (9 / 50) ^ k.val = 9 ^ k.val * 50 ^ (8 - k.val) := by
      have : (50 : ℝ) ^ 8 = 50 ^ (8 - k.val) * 50 ^ k.val := by
        rw [← pow_add]; congr 1; omega
      rw [this, div_pow]; field_simp
    rw [← getS_toReal, SNat.toReal_eq_intCast, hk]
    push_cast
    rw [← hpow]
    ring
  rw [hscale] at hrow
  exact nonneg_of_mul_nonneg_right hrow (by positivity)

theorem checkDeg8BernsteinSNat_sound {p : List Int} (h : checkDeg8BernsteinSNat p = true) :
    ∀ s : ℝ, |s| ≤ 9 / 50 → 0 ≤ ∑ k : Fin 9, ((p.getD k.val 0 : Int) : ℝ) * s ^ k.val := by
  intro s hs
  have := checkDeg8S_sound h hs
  simpa only [getSNatR_map_ofInt] using this

/-! ### Integer polynomials -/

/-- Value at `s` of the polynomial with coefficient list `p`. -/
noncomputable def evalS : List SNat → ℝ → ℝ
  | [], _ => 0
  | a :: p, s => a.toReal + s * evalS p s

def addL : List SNat → List SNat → List SNat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => a.add b :: addL p q

def scaleL (c : SNat) (p : List SNat) : List SNat := p.map fun a => c.mul a

@[simp] lemma evalS_addL (s : ℝ) : ∀ p q, evalS (addL p q) s = evalS p s + evalS q s
  | [], q => by simp [addL, evalS]
  | a :: p, [] => by simp [addL, evalS]
  | a :: p, b :: q => by simp only [addL, evalS, evalS_addL s p q, SNat.toReal_add]; ring

@[simp] lemma evalS_scaleL (c : SNat) (s : ℝ) : ∀ p, evalS (scaleL c p) s = c.toReal * evalS p s
  | [] => by simp [scaleL, evalS]
  | a :: p => by
    have ih := evalS_scaleL c s p
    simp only [scaleL, List.map_cons, evalS, SNat.toReal_mul] at ih ⊢
    rw [ih]; ring

lemma evalS_eq_sum (s : ℝ) : ∀ (p : List SNat) (n : ℕ), p.length ≤ n →
    evalS p s = ∑ k : Fin n, getSNatR p k.val * s ^ k.val
  | [], n, _ => by simp [evalS, getSNatR]
  | a :: p, 0, h => by simp at h
  | a :: p, n + 1, h => by
    rw [Fin.sum_univ_succ, evalS, evalS_eq_sum s p n (Nat.le_of_succ_le_succ h), Finset.mul_sum]
    simp only [getSNatR, Fin.val_zero, List.getElem?_cons_zero, pow_zero, mul_one, Fin.val_succ,
      List.getElem?_cons_succ]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Check for lists of length at most nine. -/
def checkPoly (p : List SNat) : Bool := Nat.ble p.length 9 && checkDeg8S p

theorem checkPoly_sound {p : List SNat} (h : checkPoly p = true) {s : ℝ} (hs : |s| ≤ 9 / 50) :
    0 ≤ evalS p s := by
  simp only [checkPoly, Bool.and_eq_true, Nat.ble_eq] at h
  rw [evalS_eq_sum s p 9 h.1]
  exact checkDeg8S_sound h.2 hs

/-! ### Cleared squared field -/

/-- Integer dot product. -/
def dotI (xs ys : List Int) : SNat :=
  let r := dotSNat (xs.map SNat.ofInt) (ys.map SNat.ofInt) 0 0
  SNat.diff r.1 r.2

lemma dotI_toReal (xs ys : List Int) (hx : ys.length ≤ 8) :
    (dotI xs ys).toReal =
      ∑ m : Fin 8, ((xs.getD m.val 0 : Int) : ℝ) * ((ys.getD m.val 0 : Int) : ℝ) := by
  have h := dotSNat_spec (xs.map SNat.ofInt) (ys.map SNat.ofInt) 0 0
  simp only [Nat.cast_zero, sub_self, zero_add] at h
  rw [dotI, SNat.toReal_diff, h, dotReal_comm, dotReal_eq_sum_fin _ _ 8 (by simpa using hx)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [getSNatR_map_ofInt, getSNatR_map_ofInt, mul_comm]

/-- Coefficients in `s` of
`d₀ (1+s²)² + d₁ (1-s⁴) + d₂ (2s+2s³) + d₃ (1-6s²+s⁴) + d₄ (4s-4s³)`. -/
def quartic (d₀ d₁ d₂ d₃ d₄ : SNat) : List SNat :=
  [(d₀.add d₁).add d₃,
   ((SNat.p 2).mul d₂).add ((SNat.p 4).mul d₄),
   ((SNat.p 2).mul d₀).add ((SNat.m 6).mul d₃),
   ((SNat.p 2).mul d₂).add ((SNat.m 4).mul d₄),
   (d₀.add ((SNat.m 1).mul d₁)).add d₃]

/-- Coefficients of the square of a quartic. -/
def sqQuartic : List SNat → List SNat
  | [a₀, a₁, a₂, a₃, a₄] =>
    let two := SNat.p 2
    [a₀.mul a₀,
     two.mul (a₀.mul a₁),
     (two.mul (a₀.mul a₂)).add (a₁.mul a₁),
     two.mul ((a₀.mul a₃).add (a₁.mul a₂)),
     (two.mul ((a₀.mul a₄).add (a₁.mul a₃))).add (a₂.mul a₂),
     two.mul ((a₁.mul a₄).add (a₂.mul a₃)),
     (two.mul (a₂.mul a₄)).add (a₃.mul a₃),
     two.mul (a₃.mul a₄),
     a₄.mul a₄]
  | _ => []

/-- Cleared numerator of field component `c`. -/
def compPoly (H : List (List (List Int))) (u : List Int) (c : Nat) : List SNat :=
  quartic (dotI ((H.getD 0 []).getD c []) u) (dotI ((H.getD 1 []).getD c []) u)
    (dotI ((H.getD 2 []).getD c []) u) (dotI ((H.getD 3 []).getD c []) u)
    (dotI ((H.getD 4 []).getD c []) u)

/-- Integer coefficients of `(D_COEFF D_U)² (1+s²)⁴ |E|²`. -/
def fieldSqPoly (H : List (List (List Int))) (u : List Int) : List SNat :=
  addL (sqQuartic (compPoly H u 0)) (addL (sqQuartic (compPoly H u 1)) (sqQuartic (compPoly H u 2)))

lemma sqQuartic_eval (d₀ d₁ d₂ d₃ d₄ : SNat) (s : ℝ) :
    evalS (sqQuartic (quartic d₀ d₁ d₂ d₃ d₄)) s =
      (d₀.toReal * (1 + s ^ 2) ^ 2 + d₁.toReal * (1 - s ^ 4) + d₂.toReal * (2 * s + 2 * s ^ 3) +
        d₃.toReal * (1 - 6 * s ^ 2 + s ^ 4) + d₄.toReal * (4 * s - 4 * s ^ 3)) ^ 2 := by
  simp only [quartic, sqQuartic, evalS, SNat.toReal_add, SNat.toReal_mul]
  simp only [SNat.toReal]
  push_cast
  ring

/-- Field component at `φ = 2 arctan s` as a rational function of `s`. -/
theorem fieldComp_two_arctan (H : List (List (List Int))) (s : ℝ) (u : Fin 8 → ℝ) (c : Fin 3) :
    fieldComp H (2 * Real.arctan s) u c =
      (harmonicAmp H u 0 c * (1 + s ^ 2) ^ 2 + harmonicAmp H u 1 c * (1 - s ^ 4) +
        harmonicAmp H u 2 c * (2 * s + 2 * s ^ 3) +
        harmonicAmp H u 3 c * (1 - 6 * s ^ 2 + s ^ 4) +
        harmonicAmp H u 4 c * (4 * s - 4 * s ^ 3)) / (1 + s ^ 2) ^ 2 := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hsum : fieldComp H (2 * Real.arctan s) u c =
      harmonicAmp H u 0 c + Real.cos (2 * Real.arctan s) * harmonicAmp H u 1 c +
      Real.sin (2 * Real.arctan s) * harmonicAmp H u 2 c +
      Real.cos (2 * (2 * Real.arctan s)) * harmonicAmp H u 3 c +
      Real.sin (2 * (2 * Real.arctan s)) * harmonicAmp H u 4 c := by
    simp only [fieldComp, harmonicBasis, Fin.sum_univ_five]
    simp
  rw [hsum, cos_two_arctan, sin_two_arctan, cos_four_arctan, sin_four_arctan]
  field_simp
  ring

lemma harmonicAmp_int (H : List (List (List Int))) (u : List Int) (hu : u.length ≤ 8) (h : Fin 5)
    (c : Fin 3) :
    harmonicAmp H (vecOfListInt u D_U) h c =
      (dotI ((H.getD h.val []).getD c.val []) u).toReal / (D_COEFF * D_U) := by
  rw [dotI_toReal _ _ hu, harmonicAmp, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [vecOfListInt]
  ring

/-- The integer polynomial equals the cleared squared field. -/
theorem fieldSqPoly_eval (H : List (List (List Int))) (u : List Int) (hu : u.length ≤ 8) (s : ℝ) :
    evalS (fieldSqPoly H u) s =
      ((D_COEFF : ℝ) * D_U) ^ 2 * (1 + s ^ 2) ^ 4 *
        fieldSq H (2 * Real.arctan s) (vecOfListInt u D_U) := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hD : (D_COEFF : ℝ) * D_U ≠ 0 := by norm_num [D_COEFF, D_U]
  have hc : ∀ c : Fin 3, evalS (sqQuartic (compPoly H u c.val)) s =
      ((D_COEFF : ℝ) * D_U) ^ 2 * (1 + s ^ 2) ^ 4 *
        fieldComp H (2 * Real.arctan s) (vecOfListInt u D_U) c ^ 2 := by
    intro c
    rw [compPoly, sqQuartic_eval, fieldComp_two_arctan]
    simp only [harmonicAmp_int H u hu]
    generalize (D_COEFF : ℝ) * D_U = D at hD
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl]
    field_simp
  rw [fieldSqPoly, evalS_addL, evalS_addL, fieldSq, Fin.sum_univ_three]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [h0, h1, h2]
  ring

/-- Coefficients of `(1 + s²)⁴`. -/
def denPoly : List SNat := [.p 1, .p 0, .p 4, .p 0, .p 6, .p 0, .p 4, .p 0, .p 1]

lemma denPoly_eval (s : ℝ) : evalS denPoly s = (1 + s ^ 2) ^ 4 := by
  simp only [denPoly, evalS, SNat.toReal]
  push_cast
  ring

/-- Upper-bound check: `|E|² ≤ B²` on the band. -/
def checkUpper (H : List (List (List Int))) (u : List Int) (B : Nat) : Bool :=
  checkPoly (addL (scaleL (.p (Nat.mul (Nat.mul B B) 100000000)) denPoly)
    (scaleL (.m 1) (fieldSqPoly H u)))

theorem checkUpper_sound {H : List (List (List Int))} {u : List Int} {B : Nat} (hu : u.length ≤ 8)
    (h : checkUpper H u B = true) {s : ℝ} (hs : |s| ≤ 9 / 50) :
    fieldSq H (2 * Real.arctan s) (vecOfListInt u D_U) ≤ (B : ℝ) ^ 2 := by
  have h1 := checkPoly_sound h hs
  rw [evalS_addL, evalS_scaleL, evalS_scaleL, denPoly_eval, fieldSqPoly_eval H u hu] at h1
  have hpos : 0 < (1 + s ^ 2) ^ 4 := by positivity
  simp only [SNat.toReal, D_COEFF, Nat.mul_eq] at h1
  push_cast at h1
  have hD : (D_U : ℝ) = 100 := by norm_num [D_U]
  rw [hD] at h1 ⊢
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith

/-- Sum of the integer field polynomials over a list of tensors. -/
def sumPoly (u : List Int) : List (List (List (List Int))) → List SNat
  | [] => []
  | H :: Hs => addL (fieldSqPoly H u) (sumPoly u Hs)

lemma sumPoly_eval (u : List Int) (hu : u.length ≤ 8) (s : ℝ) :
    ∀ Hs, evalS (sumPoly u Hs) s = ((D_COEFF : ℝ) * D_U) ^ 2 * (1 + s ^ 2) ^ 4 *
      (Hs.map fun H => fieldSq H (2 * Real.arctan s) (vecOfListInt u D_U)).sum
  | [] => by simp [sumPoly, evalS]
  | H :: Hs => by
    rw [sumPoly, evalS_addL, sumPoly_eval u hu s Hs, fieldSqPoly_eval H u hu, List.map_cons,
      List.sum_cons]
    ring

/-- Lower-bound check: `N B² ≤ ∑ |E|²` on the band, for `N` tensors. -/
def checkLower (Hs : List (List (List (List Int)))) (u : List Int) (B : Nat) : Bool :=
  checkPoly (addL (sumPoly u Hs)
    (scaleL (.m (Nat.mul (Nat.mul Hs.length (Nat.mul B B)) 100000000)) denPoly))

theorem checkLower_sound {Hs : List (List (List (List Int)))} {u : List Int} {B : Nat}
    (hu : u.length ≤ 8) (h : checkLower Hs u B = true) {s : ℝ} (hs : |s| ≤ 9 / 50) :
    (Hs.length : ℝ) * (B : ℝ) ^ 2 ≤
      (Hs.map fun H => fieldSq H (2 * Real.arctan s) (vecOfListInt u D_U)).sum := by
  have h1 := checkPoly_sound h hs
  rw [evalS_addL, evalS_scaleL, denPoly_eval, sumPoly_eval u hu] at h1
  have hpos : 0 < (1 + s ^ 2) ^ 4 := by positivity
  simp only [SNat.toReal, D_COEFF, Nat.mul_eq] at h1
  push_cast at h1
  have hD : (D_U : ℝ) = 100 := by norm_num [D_U]
  rw [hD] at h1 ⊢
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith

end DystoniaDBS
