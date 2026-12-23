/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.RotationCerv

Kernel-evaluated Bernstein checks for `uRobCervInt`: fourteen OAR probes at 145 V/m and the target
floor at 310 V/m.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_oar_Cerv : ∀ j : Fin 14, checkUpper (cOarQ.getD j.val []) uRobCervInt 145 = true := by
  decide +kernel

theorem check_tgt_Cerv : checkLower (tgtTensors 0 6) uRobCervInt 310 = true := by
  decide +kernel

end DystoniaDBS
