/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound
import DystoniaDBS.HalfAngle
import DystoniaDBS.Shannon
import DystoniaDBS.Cert.RotationCerv
import DystoniaDBS.Cert.RotationGen
import DystoniaDBS.Cert.RotationSeg
import DystoniaDBS.Cert.DualOmni
import DystoniaDBS.Cert.DualDirCerv
import DystoniaDBS.Cert.DualDirGen
import DystoniaDBS.Cert.DualDirSeg
import DystoniaDBS.Cert.DualP4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DystoniaDBS.Certs

Real-valued consequences of the kernel-evaluated checks: OAR bounds and target floors over the
rotation band, target ceilings from the dual matrices, and the failure of `uNomSeg` under rotation.
-/

@[expose] public section

namespace DystoniaDBS

theorem oar_cerv {φ : ℝ} (h : |φ| ≤ Real.pi / 9) : FeasibleOAR φ 145 uRobCerv := by
  obtain ⟨hs, hφ⟩ := tan_half_le_of_abs_le_pi_div_nine h
  intro j
  have := checkUpper_sound (by decide) (check_oar_Cerv j) hs
  rw [← hφ] at this
  exact_mod_cast this

theorem floor_cerv {φ : ℝ} (h : |φ| ≤ Real.pi / 9) :
    ((310 : ℕ) : ℝ) ^ 2 ≤ cervTargetAvgSq φ uRobCerv := by
  obtain ⟨hs, hφ⟩ := tan_half_le_of_abs_le_pi_div_nine h
  have := tgt_floor (by decide) check_tgt_Cerv hs
  rw [← hφ, mul_comm] at this
  exact (le_div_iff₀ (by norm_num)).mpr this

theorem oar_gen {φ : ℝ} (h : |φ| ≤ Real.pi / 9) : FeasibleOAR φ 145 uRobGen := by
  obtain ⟨hs, hφ⟩ := tan_half_le_of_abs_le_pi_div_nine h
  intro j
  have := checkUpper_sound (by decide) (check_oar_Gen j) hs
  rw [← hφ] at this
  exact_mod_cast this

theorem floor_gen {φ : ℝ} (h : |φ| ≤ Real.pi / 9) :
    ((744 : ℕ) : ℝ) ^ 2 ≤ genTargetAvgSq φ uRobGen := by
  obtain ⟨hs, hφ⟩ := tan_half_le_of_abs_le_pi_div_nine h
  have := tgt_floor (by decide) check_tgt_Gen hs
  rw [← hφ, mul_comm] at this
  exact (le_div_iff₀ (by norm_num)).mpr this

theorem oar_seg {φ : ℝ} (h : |φ| ≤ Real.pi / 9) : FeasibleOAR φ 145 uRobSeg := by
  obtain ⟨hs, hφ⟩ := tan_half_le_of_abs_le_pi_div_nine h
  intro j
  have := checkUpper_sound (by decide) (check_oar_Seg j) hs
  rw [← hφ] at this
  exact_mod_cast this

theorem floor_seg {φ : ℝ} (h : |φ| ≤ Real.pi / 9) :
    ((537 : ℕ) : ℝ) ^ 2 ≤ segTargetAvgSq φ uRobSeg := by
  obtain ⟨hs, hφ⟩ := tan_half_le_of_abs_le_pi_div_nine h
  have := tgt_floor (by decide) check_tgt_Seg hs
  rw [← hφ, mul_comm] at this
  exact (le_div_iff₀ (by norm_num)).mpr this

theorem ceiling_omni_cerv {u : Fin 8 → ℝ} (ho : IsOmnidirectional u) (hh : FeasibleHardware u)
    (hu : FeasibleOAR 0 150 u) :
    cervTargetAvgSq 0 u ≤ (sdpOmniCerv_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpOmniCerv (by decide +kernel) u ![u 0 / 3, u 1, u 4, u 7 / 3] (rowDot_omniT ho)
    (fun j c => fieldComp (cOarQ.getD j []) 0 u c) (fun i c => fieldComp (cTgtQ.getD i []) 0 u c)
    (fun j c => rowDot_phase0 cOarQ j c u) (fun i c => rowDot_phase0 cTgtQ i c u) hu hh

theorem ceiling_dir_cerv {u : Fin 8 → ℝ} (hh : FeasibleHardware u)
    (hu : FeasibleOAR 0 150 u) :
    cervTargetAvgSq 0 u ≤ (sdpDirCerv_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpDirCerv (by decide +kernel) u u (fun _ => rfl)
    (fun j c => fieldComp (cOarQ.getD j []) 0 u c) (fun i c => fieldComp (cTgtQ.getD i []) 0 u c)
    (fun j c => rowDot_phase0 cOarQ j c u) (fun i c => rowDot_phase0 cTgtQ i c u) hu hh

theorem ceiling_omni_gen {u : Fin 8 → ℝ} (ho : IsOmnidirectional u) (hh : FeasibleHardware u)
    (hu : FeasibleOAR 0 150 u) :
    genTargetAvgSq 0 u ≤ (sdpOmniGen_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpOmniGen (by decide +kernel) u ![u 0 / 3, u 1, u 4, u 7 / 3] (rowDot_omniT ho)
    (fun j c => fieldComp (cOarQ.getD j []) 0 u c) (fun i c => fieldComp (cTgtQ.getD i []) 0 u c)
    (fun j c => rowDot_phase0 cOarQ j c u) (fun i c => rowDot_phase0 cTgtQ i c u) hu hh

theorem ceiling_dir_gen {u : Fin 8 → ℝ} (hh : FeasibleHardware u)
    (hu : FeasibleOAR 0 150 u) :
    genTargetAvgSq 0 u ≤ (sdpDirGen_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpDirGen (by decide +kernel) u u (fun _ => rfl)
    (fun j c => fieldComp (cOarQ.getD j []) 0 u c) (fun i c => fieldComp (cTgtQ.getD i []) 0 u c)
    (fun j c => rowDot_phase0 cOarQ j c u) (fun i c => rowDot_phase0 cTgtQ i c u) hu hh

theorem ceiling_omni_seg {u : Fin 8 → ℝ} (ho : IsOmnidirectional u) (hh : FeasibleHardware u)
    (hu : FeasibleOAR 0 150 u) :
    segTargetAvgSq 0 u ≤ (sdpOmniSeg_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpOmniSeg (by decide +kernel) u ![u 0 / 3, u 1, u 4, u 7 / 3] (rowDot_omniT ho)
    (fun j c => fieldComp (cOarQ.getD j []) 0 u c) (fun i c => fieldComp (cTgtQ.getD i []) 0 u c)
    (fun j c => rowDot_phase0 cOarQ j c u) (fun i c => rowDot_phase0 cTgtQ i c u) hu hh

theorem ceiling_dir_seg {u : Fin 8 → ℝ} (hh : FeasibleHardware u)
    (hu : FeasibleOAR 0 150 u) :
    segTargetAvgSq 0 u ≤ (sdpDirSeg_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpDirSeg (by decide +kernel) u u (fun _ => rfl)
    (fun j c => fieldComp (cOarQ.getD j []) 0 u c) (fun i c => fieldComp (cTgtQ.getD i []) 0 u c)
    (fun j c => rowDot_phase0 cOarQ j c u) (fun i c => rowDot_phase0 cTgtQ i c u) hu hh

theorem ceiling_p4 {u : Fin 8 → ℝ} (hu : FeasibleP4 150 u) :
    p4SegTargetAvgSq u ≤ (sdpP4Infeas_gammaNum : ℝ) / D_DUAL :=
  sdp_bound (by norm_num) check_sdpP4Infeas (by decide +kernel) u u (fun _ => rfl)
    (fun j c => staticComp (lOarP4Int.getD j []) u c)
    (fun i c => staticComp (lTgtP4Int.getD i []) u c)
    (fun j c => rowDot_static lOarP4Int j c u) (fun i c => rowDot_static lTgtP4Int i c u) hu.1 hu.2

/-! ### Failure of `uNomSeg` under rotation -/

theorem nom_safe_at_zero : FeasibleOAR 0 150 uNomSeg := by
  intro j
  have := checkAtZero_sound (by decide) (check_nom_zero j)
  exact_mod_cast this

theorem nom_fails :
    (286 : ℝ) ^ 2 < oarFieldSq ⟨3, by decide⟩ (-(2 * Real.arctan (176 / 1000))) uNomSeg := by
  have h := fieldSqPoly_eval (cOarQ.getD 3 []) uNomSegInt (by decide) (-(176 / 1000))
  rw [nom_poly_breach, Real.arctan_neg, mul_neg] at h
  have hD : (D_U : ℝ) = 100 := by norm_num [D_U]
  have hC : (D_COEFF : ℝ) = 100 := by norm_num [D_COEFF]
  change _ < fieldSq (cOarQ.getD 3 []) _ (vecOfListInt uNomSegInt D_U)
  generalize fieldSq (cOarQ.getD 3 []) (-(2 * Real.arctan (176 / 1000)))
    (vecOfListInt uNomSegInt D_U) = x at h ⊢
  rw [hD, hC] at h
  simp only [evalS, SNat.toReal] at h
  norm_num at h ⊢
  linarith

end DystoniaDBS
