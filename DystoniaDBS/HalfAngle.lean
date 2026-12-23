/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DystoniaDBS.HalfAngle

Rational parameterization `φ = 2 arctan s`: closed forms for the first two harmonics, and the
inclusion of the rotation band `|φ| ≤ π/9` in `|s| ≤ 9/50`.
-/

@[expose] public section

namespace DystoniaDBS

theorem cos_two_arctan (s : ℝ) :
    Real.cos (2 * Real.arctan s) = (1 - s ^ 2) / (1 + s ^ 2) := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hpos.le]
  field_simp
  ring

theorem sin_two_arctan (s : ℝ) :
    Real.sin (2 * Real.arctan s) = (2 * s) / (1 + s ^ 2) := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have h : Real.sin (2 * Real.arctan s) = 2 * s * (1 / Real.sqrt (1 + s ^ 2)) ^ 2 := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]; ring
  rw [h, div_pow, one_pow, Real.sq_sqrt hpos.le]
  ring

theorem cos_four_arctan (s : ℝ) :
    Real.cos (2 * (2 * Real.arctan s)) = (1 - 6 * s ^ 2 + s ^ 4) / (1 + s ^ 2) ^ 2 := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [Real.cos_two_mul, cos_two_arctan]
  field_simp
  ring

theorem sin_four_arctan (s : ℝ) :
    Real.sin (2 * (2 * Real.arctan s)) = (4 * s - 4 * s ^ 3) / (1 + s ^ 2) ^ 2 := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [Real.sin_two_mul, sin_two_arctan, cos_two_arctan]
  field_simp
  ring

private theorem tan_pi_div_eighteen_bounds :
    (176 : ℝ) / 1000 ≤ Real.tan (Real.pi / 18) ∧ Real.tan (Real.pi / 18) ≤ 9 / 50 := by
  have hlo := Real.pi_gt_d4
  have hhi := Real.pi_lt_d4
  obtain ⟨x, hx⟩ : ∃ x, x = Real.pi / 18 := ⟨_, rfl⟩
  have h1 : 0.17452 ≤ x := by rw [hx]; linarith
  have h2 : x ≤ 0.17454 := by rw [hx]; linarith
  have h0 : 0 ≤ x := by linarith
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have hs := abs_le.mp (Real.sin_bound habs)
  have hc := abs_le.mp (Real.cos_bound habs)
  rw [abs_of_nonneg h0] at hs hc
  have p2 : x ^ 2 ≤ 0.17454 ^ 2 := pow_le_pow_left₀ h0 h2 2
  have p2' : 0.17452 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have p3 : x ^ 3 ≤ 0.17454 ^ 3 := pow_le_pow_left₀ h0 h2 3
  have p3' : 0 ≤ x ^ 3 := by positivity
  have p4 : x ^ 4 ≤ 0.17454 ^ 4 := pow_le_pow_left₀ h0 h2 4
  have p5 : x ^ 5 ≤ 0.17454 ^ 5 := pow_le_pow_left₀ h0 h2 5
  have hcpos : 0 < Real.cos x := by norm_num at p2 p4; linarith [hc.1]
  rw [← hx, Real.tan_eq_sin_div_cos, le_div_iff₀ hcpos, div_le_iff₀ hcpos]
  norm_num at p2 p2' p3 p4 p5
  constructor
  · linarith [hs.1, hc.2]
  · linarith [hs.2, hc.1]

/-- `|φ| ≤ π/9` gives `φ = 2 arctan s` with `s = tan (φ/2)`, `|s| ≤ 9/50`. -/
theorem tan_half_le_of_abs_le_pi_div_nine {φ : ℝ} (h : |φ| ≤ Real.pi / 9) :
    |Real.tan (φ / 2)| ≤ 9 / 50 ∧ φ = 2 * Real.arctan (Real.tan (φ / 2)) := by
  have hp := Real.pi_pos
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have key : ∀ y : ℝ, -(Real.pi / 18) ≤ y → y ≤ Real.pi / 18 → Real.tan y ≤ 9 / 50 := by
    intro y hy1 hy2
    refine le_trans ?_ tan_pi_div_eighteen_bounds.2
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hy2
  refine ⟨abs_le.mpr ⟨?_, key _ (by linarith) (by linarith)⟩, ?_⟩
  · have := key (-(φ / 2)) (by linarith) (by linarith)
    rw [Real.tan_neg] at this
    linarith
  · rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

/-- The failure angle `-2 arctan 0.176` lies in the band `|φ| ≤ π/9`. -/
theorem abs_two_arctan_176_le_pi_div_nine :
    |-(2 * Real.arctan ((176 : ℝ) / 1000))| ≤ Real.pi / 9 := by
  have hp := Real.pi_pos
  have h1 : Real.arctan ((176 : ℝ) / 1000) ≤ Real.pi / 18 := by
    have := Real.arctan_strictMono.monotone tan_pi_div_eighteen_bounds.1
    rwa [Real.arctan_tan (by linarith) (by linarith)] at this
  have h0 : 0 ≤ Real.arctan ((176 : ℝ) / 1000) := Real.arctan_nonneg.mpr (by norm_num)
  rw [abs_neg, abs_of_nonneg (by linarith)]
  linarith

end DystoniaDBS
