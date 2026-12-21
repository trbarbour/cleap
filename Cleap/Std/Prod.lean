import Cleap.Std.ProdCore
import Cleap.Std.ProdInst
import Cleap.Std.ProdBranch
import Cleap.Std.ProdDemand
import Cleap.Std.ProdGen
import Cleap.Std.ProdProj
import Cleap.Std.ProdLegal
import Cleap.Std.ProdProjSem
library_module generator

/-!
# Cleap.Std.Prod: the one owner of the product lift, with its instances (steps P2.1, P6.5)

doc/TASK-P6.md J8; doc/TASK-P2.md O1, O2. The public module of the product's owner: it exports
the lift with its typing table (`Cleap.Std.ProdCore`, internal) and the owner's instances on the
split interface (`Cleap.Std.ProdInst`: `Semantics`, `TermTyping`, `Simulates`, `Agrees`), so a
client sees the instances wherever it sees the lift (I3, pinned in `Cleap.Bridge.ProdOwnerOnly`).
Since step P8 it also exports the branch operations (`Cleap.Std.ProdBranch`: `BranchProbe`,
`BranchTerm`, `LawfulAlts`), so a pair program runs through the witness stream, and since step
P10 the demand bound (`Cleap.Std.ProdDemand`: `DemandBound`, at every scope since P12.2), so the
derivation from a joint meaning applies to a pair result, and what the generator's walks need for a
pair result (`Cleap.Std.ProdGen`: `TypedShape`, goodness from the scope predicate).
Until step P6 a module that imported the lift without the `Cleap` root (`Cleap.Tests.Basic`, for
instance) saw no instances (REPORT-P5 proposal 7).

`deriving Lifted` for `Prod` anywhere but `Cleap.Std.ProdCore` is refused, naming this module
(`Cleap.Meta.checkLiftOwner`). The hand-written reference implementation of a pair,
`KicsLean.Pair.L`, stays as the reference.
-/
