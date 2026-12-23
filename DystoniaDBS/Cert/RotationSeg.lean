/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.RotationSeg

Kernel-evaluated Bernstein checks for `uRobSegInt`: fourteen OAR probes at 145 V/m and the target
floor at 537 V/m.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_oar_Seg : ∀ j : Fin 14, checkUpper (cOarQ.getD j.val []) uRobSegInt 145 = true := by
  decide +kernel

theorem check_tgt_Seg : checkLower (tgtTensors 0 12) uRobSegInt 537 = true := by
  decide +kernel

/-! The vector `uNomSegInt`, tuned at `φ = 0` only. -/

theorem check_nom_zero : ∀ j : Fin 14,
    checkAtZero (cOarQ.getD j.val []) uNomSegInt 150 = true := by
  decide +kernel

theorem nom_poly_breach : fieldSqPoly (cOarQ.getD 3 []) uNomSegInt =
    [.p 2209172554445, .m 19401464363092, .p 72249967350124, .m 181397838617868, .p 381446867237438, .m 579874082512476, .p 758828415068524, .m 684673226141860, .p 433690756671309] := by
  decide +kernel

end DystoniaDBS
