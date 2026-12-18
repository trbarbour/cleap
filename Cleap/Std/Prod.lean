import Cleap.Std.ProdCore
import Cleap.Std.ProdInst

/-!
# Cleap.Std.Prod: the one owner of the product lift, with its instances (steps P2.1, P6.5)

doc/TASK-P6.md J8; doc/TASK-P2.md O1, O2. The public module of the product's owner: it exports
the lift with its typing table (`Cleap.Std.ProdCore`, internal) and the owner's instances on the
split interface (`Cleap.Std.ProdInst`: `Semantics`, `TermTyping`, `Simulates`, `Agrees`), so a
client sees the instances wherever it sees the lift (I3, pinned in `Cleap.Bridge.ProdOwnerOnly`).
Until step P6 a module that imported the lift without the `Cleap` root (`Cleap.Tests.Basic`, for
instance) saw no instances (REPORT-P5 proposal 7).

`deriving Lifted` for `Prod` anywhere but `Cleap.Std.ProdCore` is refused, naming this module
(`Cleap.Meta.checkLiftOwner`). The hand-written reference implementation of a pair,
`KicsLean.Pair.L`, stays as the reference.
-/
