/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DystoniaDBS.Shannon

Contact areas, the charge-density limit implied by the current limits, and charge balance.
-/

@[expose] public section

namespace DystoniaDBS

theorem contactArea_segment {m : Fin 8} (h : ¬(m.val = 0 ∨ m.val = 7)) :
    (1602 : ℝ) / 100000 < contactAreaCM2 m := by
  have hp := Real.pi_gt_d4
  simp only [contactAreaCM2, contactArcRad, leadRadiusMM, contactLengthMM, h, ↓reduceIte]
  linarith

theorem contactArea_ring {m : Fin 8} (h : m.val = 0 ∨ m.val = 7) :
    (6408 : ℝ) / 100000 < contactAreaCM2 m := by
  have hp := Real.pi_gt_d4
  simp only [contactAreaCM2, contactArcRad, leadRadiusMM, contactLengthMM, h, ↓reduceIte]
  linarith

theorem iCap_segment {m : Fin 8} (h : ¬(m.val = 0 ∨ m.val = 7)) : iCap m = 4 := by
  fin_cases m <;> simp [iCap, I_CAP_INT] at h ⊢

theorem iCap_ring {m : Fin 8} (h : m.val = 0 ∨ m.val = 7) : iCap m = 8 := by
  fin_cases m <;> simp [iCap, I_CAP_INT] at h ⊢

/-- The current limits imply the charge-density limit. -/
theorem shannonSafe_of_feasible {u : Fin 8 → ℝ} (hu : FeasibleHardware u) : ShannonSafe u := by
  intro m
  have hm := hu m
  unfold chargeDensityUCPerCM2 pulseWidthUs
  by_cases h : m.val = 0 ∨ m.val = 7
  · have hA := contactArea_ring h
    rw [iCap_ring h] at hm
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have hA := contactArea_segment h
    rw [iCap_segment h] at hm
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem charge_balance (u : Fin 8 → ℝ) : ∑ m, u m + monopolarCaseCurrent u = 0 := by
  unfold monopolarCaseCurrent; ring

theorem feasible_uRobCerv : FeasibleHardware uRobCerv := by
  intro m
  fin_cases m <;> norm_num [uRobCerv, vecOfListInt, uRobCervInt, iCap, I_CAP_INT, D_U, abs_le]

theorem feasible_uRobGen : FeasibleHardware uRobGen := by
  intro m
  fin_cases m <;> norm_num [uRobGen, vecOfListInt, uRobGenInt, iCap, I_CAP_INT, D_U, abs_le]

theorem feasible_uRobSeg : FeasibleHardware uRobSeg := by
  intro m
  fin_cases m <;> norm_num [uRobSeg, vecOfListInt, uRobSegInt, iCap, I_CAP_INT, D_U, abs_le]

theorem feasible_uNomSeg : FeasibleHardware uNomSeg := by
  intro m
  fin_cases m <;> norm_num [uNomSeg, vecOfListInt, uNomSegInt, iCap, I_CAP_INT, D_U, abs_le]

theorem case_uRobCerv : monopolarCaseCurrent uRobCerv = 41 / 100 := by
  norm_num [monopolarCaseCurrent, uRobCerv, vecOfListInt, uRobCervInt, D_U, Fin.sum_univ_succ]

theorem case_uRobGen : monopolarCaseCurrent uRobGen = 99 / 100 := by
  norm_num [monopolarCaseCurrent, uRobGen, vecOfListInt, uRobGenInt, D_U, Fin.sum_univ_succ]

theorem case_uRobSeg : monopolarCaseCurrent uRobSeg = 96 / 100 := by
  norm_num [monopolarCaseCurrent, uRobSeg, vecOfListInt, uRobSegInt, D_U, Fin.sum_univ_succ]

end DystoniaDBS
