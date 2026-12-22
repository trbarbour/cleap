import Cleap.Bridge.B7Base
import Cleap.Bridge.B7FastA

/-!
# Cleap.Tests.E14ThirdB7: a third derivation of B7's claims (step E14.1, T1)

doc/TASK-E14.md S1. `Cleap.Bridge.B7Names` and `Cleap.Bridge.B7NamesOne` derive the claims of
`Cleap.Bridge.B7Base.b7q` independently, a listed exception for those two modules. This module derives
them a third time; `lake exe coverage` refuses it in `Cleap.Tests.E14ThirdB7Joint`.
-/

#guard_msgs (drop info) in
#logic_derive_claims Cleap.Bridge.B7Base.b7q at Cleap.Bridge.B7FastA.fast
