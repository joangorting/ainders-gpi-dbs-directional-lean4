/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.RotationGen

Kernel-evaluated Bernstein checks for `uRobGenInt`: fourteen OAR probes at 145 V/m and the target
floor at 744 V/m.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_oar_Gen : ∀ j : Fin 14, checkUpper (cOarQ.getD j.val []) uRobGenInt 145 = true := by
  decide +kernel

theorem check_tgt_Gen : checkLower (tgtTensors 6 6) uRobGenInt 744 = true := by
  decide +kernel

end DystoniaDBS
