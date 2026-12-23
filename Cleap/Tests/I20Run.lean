module

meta import KicsLean.Core

/-!
# Cleap.Tests.I20Run: a client that runs the lifted types' functions without seeing them (step I20, N6)

`meta import` gives the compiled code, as in `Cleap.Tests.I18Run`. So this file is built again when the code of a hidden
body changes, and `Cleap.Tests.I20Client` isn't (`scripts/module_chain.py`).
-/

namespace Cleap.Tests.I20Run

open KicsLean

#guard (N.L.ofNat 3).toNat? == some 3
#guard (N.L.hole (.prog [])).toNat? == none
#guard (Bool.L.ofBool true).toBool? == some true
#guard Supply.root.split.2.id == .prog [1]
#guard ID.child 1 (.prog [0]) == .arg 1 (.prog [0])
#guard ID.child 1 (.prog [0]) != .arg 0 (.prog [0])

end Cleap.Tests.I20Run
