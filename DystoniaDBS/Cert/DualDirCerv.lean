/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.DualDirCerv

Kernel-evaluated positive-semidefiniteness checks of the dual matrices built from the lead field.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_sdpDirCerv :
    sdpCheck 8 id 0 6 (phase0Row cOarQ) (phase0Row cTgtQ) sdpDirCerv_lam sdpDirCerv_mu sdpDirCerv_R = true := by
  decide +kernel

end DystoniaDBS
