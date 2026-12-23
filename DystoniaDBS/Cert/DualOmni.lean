/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.DualOmni

Kernel-evaluated positive-semidefiniteness checks of the dual matrices built from the lead field.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_sdpOmniCerv :
    sdpCheck 4 omniT 0 6 (phase0Row cOarQ) (phase0Row cTgtQ) sdpOmniCerv_lam sdpOmniCerv_mu sdpOmniCerv_R = true := by
  decide +kernel

theorem check_sdpOmniGen :
    sdpCheck 4 omniT 6 6 (phase0Row cOarQ) (phase0Row cTgtQ) sdpOmniGen_lam sdpOmniGen_mu sdpOmniGen_R = true := by
  decide +kernel

theorem check_sdpOmniSeg :
    sdpCheck 4 omniT 0 12 (phase0Row cOarQ) (phase0Row cTgtQ) sdpOmniSeg_lam sdpOmniSeg_mu sdpOmniSeg_R = true := by
  decide +kernel

end DystoniaDBS
