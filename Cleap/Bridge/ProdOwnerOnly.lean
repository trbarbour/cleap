import Cleap.Std.Prod

/-!
# I3 of step P6: a module that imports the owner's public module only

doc/TASK-P6.md J8, I3. Only `Cleap.Std.Prod` is imported (not the `Cleap` root): the lift and the
owner's instances are both in scope, nested pairs included, and a second derivation is refused,
naming the public module.
-/

namespace Cleap.Bridge.ProdOwnerOnly

open KicsLean

example : Semantics (Prod.L N.L N.L) (Nat × Nat) := inferInstance
example : TermTyping (Prod.L N.L N.L) (Nat × Nat) := inferInstance
example : Simulates (Prod.L N.L N.L) (Nat × Nat) := inferInstance
example : Agrees (Prod.L N.L N.L) (Nat × Nat) := inferInstance
example : Simulates (Prod.L N.L (Prod.L KicsLean.Bool.L N.L)) (Nat × (Bool × Nat)) := inferInstance
-- Step P8 (I6): the branch operations come with the public module too.
example : BranchProbe (Prod.L N.L N.L) := inferInstance
example : BranchTerm (Prod.L N.L N.L) (Nat × Nat) := inferInstance
example : LawfulAlts (Prod.L N.L N.L) := inferInstance
example : LawfulBProbe (Prod.L N.L N.L) := inferInstance
example : BranchTerm (Prod.L N.L (Prod.L KicsLean.Bool.L N.L)) (Nat × (Bool × Nat)) := inferInstance

/--
error: logic: `Prod` is already lifted: `Prod.L` comes from module `Cleap.Std.ProdCore`; its lift has one owner, `Cleap.Std.Prod`, which every client imports instead of deriving it again (doc/TASK-P2.md O2)
-/
#guard_msgs in
deriving instance Lifted for Prod

end Cleap.Bridge.ProdOwnerOnly
