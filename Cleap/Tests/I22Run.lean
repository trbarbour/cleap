module

meta import KicsLean.Equality

/-!
# Cleap.Tests.I22Run: a client that runs `Lifted` and `Meaning` without seeing them (step I22, T4)

`meta import` gives the compiled code, as in `Cleap.Tests.I20Run`. So this file is built again when the code of a hidden
body changes, and `Cleap.Tests.I22Client` isn't (`scripts/module_chain.py`).
-/

namespace Cleap.Tests.I22Run

open KicsLean

/-- Every variable is the number 1. -/
meta def ones : Valuation := fun
  | .arg _ _ => .app 0 []
  | .prog _ => .app 1 [.app 0 []]

#guard (add.L 2 (N.L.ofNat 2) (N.L.ofNat 3)).toNat? == some 5
#guard N.L.sem ones (add.L 3 (.hole (.prog [0])) (N.L.ofNat 2)) matches .value 3
#guard Bool.L.sem ones (unify Supply.root (N.L.hole (.prog [0])) (N.L.ofNat 1)) matches .value true
#guard Bool.L.sem ones (unify Supply.root (N.L.hole (.prog [0])) (N.L.ofNat 2)) matches .fail

end Cleap.Tests.I22Run
