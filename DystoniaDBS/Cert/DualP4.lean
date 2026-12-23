/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DystoniaDBS.Cert.Sound

/-!
# DystoniaDBS.Cert.DualP4

Kernel-evaluated positive-semidefiniteness checks of the dual matrices built from the lead field.
-/

@[expose] public section

namespace DystoniaDBS

theorem check_sdpP4Infeas :
    sdpCheck 8 id 0 12 (staticRow lOarP4Int) (staticRow lTgtP4Int) sdpP4Infeas_lam sdpP4Infeas_mu sdpP4Infeas_R = true := by
  decide +kernel

end DystoniaDBS
