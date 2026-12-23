/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Defs
import DystoniaDBS.Bernstein
import DystoniaDBS.Certs
import DystoniaDBS.CholeskyNat
import DystoniaDBS.HalfAngle
import DystoniaDBS.Shannon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DystoniaDBS.Main

Proofs of the eight statements exported by `Solution.lean`.
-/

@[expose] public section

namespace DystoniaDBS

theorem stereographic_harmonic_and_bernstein_engine_proof :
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
      ∀ s : ℝ, |s| ≤ 9 / 50 → 0 ≤ ∑ k : Fin 9, p k * s ^ k.val) := by
  refine ⟨fun s => ⟨cos_two_arctan s, sin_two_arctan s, cos_four_arctan s, sin_four_arctan s⟩,
    fun φ h => tan_half_le_of_abs_le_pi_div_nine h, fieldComp_two_arctan,
    fun d t h0 h1 => ⟨fun k => bernBasis_nonneg d k h0 h1, bernBasis_sum_fin d t,
      fun b hb => bernEval_nonneg_of_coeffs_nonneg d b hb h0 h1⟩,
    power_eq_bernEval, fun p hp s hs => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have h := power_eq_bernEval p ((s * (50 / 9) + 1) / 2)
  rw [show 9 / 50 * (2 * ((s * (50 / 9) + 1) / 2) - 1) = s by ring] at h
  rw [h]
  exact bernEval_nonneg_of_coeffs_nonneg 8 _ hp (by linarith) (by linarith)

theorem sdp_dual_and_perturbation_engine_proof :
    (∀ (n k : ℕ) (Q₀ : Fin n → Fin n → ℝ) (Q : Fin k → Fin n → Fin n → ℝ) (b lam : Fin k → ℝ),
      (∀ j, 0 ≤ lam j) →
      (∀ v, 0 ≤ quadForm (fun a c => ∑ j, lam j * Q j a c - Q₀ a c) v) →
      (∀ u : Fin n → ℝ, (∀ j, quadForm (Q j) u ≤ b j) → quadForm Q₀ u ≤ ∑ j, lam j * b j) ∧
      ∀ τ : ℝ, ∑ j, lam j * b j < τ →
        ¬ ∃ u : Fin n → ℝ, (∀ j, quadForm (Q j) u ≤ b j) ∧ τ ≤ quadForm Q₀ u) ∧
    (∀ (v₀ v : Fin 3 → ℝ) (Esafe δ Eavoid : ℝ), 0 ≤ Esafe → 0 ≤ δ → Esafe + δ ≤ Eavoid →
      ∑ c, v₀ c ^ 2 ≤ Esafe ^ 2 → ∑ c, (v c - v₀ c) ^ 2 ≤ δ ^ 2 → ∑ c, v c ^ 2 ≤ Eavoid ^ 2) :=
  ⟨fun _ _ Q₀ Q b lam hlam hpsd => ⟨qcqp_dual_upper_bound Q₀ Q b lam hlam hpsd,
    qcqp_dual_infeasible Q₀ Q b lam hlam hpsd⟩, norm_perturbation_transfer⟩

theorem shannon_charge_density_and_hardware_safety_proof :
    (∀ m : Fin 8, (m.val = 0 ∨ m.val = 7 → 6408 / 100000 < contactAreaCM2 m) ∧
      (¬(m.val = 0 ∨ m.val = 7) → 1602 / 100000 < contactAreaCM2 m)) ∧
    (∀ u : Fin 8 → ℝ, FeasibleHardware u → ShannonSafe u) ∧
    (FeasibleHardware uRobCerv ∧ FeasibleHardware uRobGen ∧ FeasibleHardware uRobSeg) ∧
    (∀ u : Fin 8 → ℝ, ∑ m, u m + monopolarCaseCurrent u = 0) ∧
    (monopolarCaseCurrent uRobCerv = 41 / 100 ∧ monopolarCaseCurrent uRobGen = 99 / 100 ∧
      monopolarCaseCurrent uRobSeg = 96 / 100) :=
  ⟨fun _ => ⟨contactArea_ring, contactArea_segment⟩, fun _ => shannonSafe_of_feasible,
    ⟨feasible_uRobCerv, feasible_uRobGen, feasible_uRobSeg⟩, charge_balance,
    case_uRobCerv, case_uRobGen, case_uRobSeg⟩

theorem cervical_gpi_continuous_rotation_certified_proof :
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      FeasibleOAR φ 145 uRobCerv ∧ 310 ^ 2 ≤ cervTargetAvgSq φ uRobCerv ∧
      ∀ (j : Fin 14) (E : Fin 3 → ℝ),
        ∑ c, (E c - fieldComp (cOarQ.getD j.val []) φ uRobCerv c) ^ 2 ≤ 5 ^ 2 →
          ∑ c, E c ^ 2 ≤ 150 ^ 2) ∧
    FeasibleHardware uRobCerv ∧ ShannonSafe uRobCerv :=
  ⟨fun φ h => ⟨oar_cerv h, by exact_mod_cast floor_cerv h, fun j E hE =>
      norm_perturbation_transfer _ E 145 5 150 (by norm_num) (by norm_num) (by norm_num)
        (oar_cerv h j) hE⟩,
    feasible_uRobCerv, shannonSafe_of_feasible feasible_uRobCerv⟩

theorem generalized_gpi_continuous_rotation_certified_proof :
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      FeasibleOAR φ 145 uRobGen ∧ 744 ^ 2 ≤ genTargetAvgSq φ uRobGen ∧
      ∀ (j : Fin 14) (E : Fin 3 → ℝ),
        ∑ c, (E c - fieldComp (cOarQ.getD j.val []) φ uRobGen c) ^ 2 ≤ 5 ^ 2 →
          ∑ c, E c ^ 2 ≤ 150 ^ 2) ∧
    FeasibleHardware uRobGen ∧ ShannonSafe uRobGen :=
  ⟨fun φ h => ⟨oar_gen h, by exact_mod_cast floor_gen h, fun j E hE =>
      norm_perturbation_transfer _ E 145 5 150 (by norm_num) (by norm_num) (by norm_num)
        (oar_gen h j) hE⟩,
    feasible_uRobGen, shannonSafe_of_feasible feasible_uRobGen⟩

theorem segmental_joint_continuous_rotation_certified_proof :
    (∀ φ : ℝ, |φ| ≤ Real.pi / 9 →
      FeasibleOAR φ 145 uRobSeg ∧ 537 ^ 2 ≤ segTargetAvgSq φ uRobSeg ∧
      ∀ (j : Fin 14) (E : Fin 3 → ℝ),
        ∑ c, (E c - fieldComp (cOarQ.getD j.val []) φ uRobSeg c) ^ 2 ≤ 5 ^ 2 →
          ∑ c, E c ^ 2 ≤ 150 ^ 2) ∧
    (FeasibleHardware uRobSeg ∧ ShannonSafe uRobSeg) ∧
    (FeasibleHardware uNomSeg ∧ FeasibleOAR 0 150 uNomSeg ∧
      |-(2 * Real.arctan (176 / 1000))| ≤ Real.pi / 9 ∧
      286 ^ 2 < oarFieldSq ⟨3, by decide⟩ (-(2 * Real.arctan (176 / 1000))) uNomSeg) :=
  ⟨fun φ h => ⟨oar_seg h, by exact_mod_cast floor_seg h, fun j E hE =>
      norm_perturbation_transfer _ E 145 5 150 (by norm_num) (by norm_num) (by norm_num)
        (oar_seg h j) hE⟩,
    ⟨feasible_uRobSeg, shannonSafe_of_feasible feasible_uRobSeg⟩,
    feasible_uNomSeg, nom_safe_at_zero, abs_two_arctan_176_le_pi_div_nine, nom_fails⟩

theorem global_optimality_and_strict_directional_separation_proof :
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
      segTargetAvgSq 0 w ≤ 7931432264 / 10000) := by
  refine ⟨fun w ho hh hu => ?_, fun w ho hh hu => ?_, fun w ho hh hu => ?_,
    fun w hh hu => ⟨?_, ?_, ?_⟩⟩
  · have h := ceiling_omni_cerv ho hh hu
    norm_num [sdpOmniCerv_gammaNum, D_DUAL] at h
    refine ⟨by linarith, fun φ hφ => ?_⟩
    have h2 := floor_cerv hφ
    norm_num at h2
    linarith
  · have h := ceiling_omni_gen ho hh hu
    norm_num [sdpOmniGen_gammaNum, D_DUAL] at h
    refine ⟨by linarith, fun φ hφ => ?_⟩
    have h2 := floor_gen hφ
    norm_num at h2
    linarith
  · have h := ceiling_omni_seg ho hh hu
    norm_num [sdpOmniSeg_gammaNum, D_DUAL] at h
    refine ⟨by linarith, fun φ hφ => ?_⟩
    have h2 := floor_seg hφ
    norm_num at h2
    linarith
  · have h := ceiling_dir_cerv hh hu
    norm_num [sdpDirCerv_gammaNum, D_DUAL] at h
    linarith
  · have h := ceiling_dir_gen hh hu
    norm_num [sdpDirGen_gammaNum, D_DUAL] at h
    linarith
  · have h := ceiling_dir_seg hh hu
    norm_num [sdpDirSeg_gammaNum, D_DUAL] at h
    linarith

theorem malpositioned_lead_infeasibility_certified_proof :
    (∀ u : Fin 8 → ℝ, FeasibleP4 150 u → p4SegTargetAvgSq u ≤ 13905000 / 10000) ∧
    (¬ ∃ u : Fin 8 → ℝ, FeasibleP4 150 u ∧ 38 ^ 2 ≤ p4SegTargetAvgSq u) ∧
    (¬ ∃ u : Fin 8 → ℝ, FeasibleP4 150 u ∧ 150 ^ 2 ≤ p4SegTargetAvgSq u) := by
  have key : ∀ u : Fin 8 → ℝ, FeasibleP4 150 u → p4SegTargetAvgSq u ≤ 13905000 / 10000 := by
    intro u hu
    have h := ceiling_p4 hu
    norm_num [sdpP4Infeas_gammaNum, D_DUAL] at h
    linarith
  refine ⟨key, ?_, ?_⟩ <;>
  · rintro ⟨u, hu, h⟩
    have := key u hu
    norm_num at h
    linarith

end DystoniaDBS
