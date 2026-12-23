/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.DualDirSeg

Kernel-evaluated positive-semidefiniteness checks of the dual matrices built from the lead field.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_sdpDirSeg :
    sdpCheck 8 id 0 12 (phase0Row cOarQ) (phase0Row cTgtQ) sdpDirSeg_lam sdpDirSeg_mu sdpDirSeg_R = true := by
  decide +kernel

end DystoniaDBS
