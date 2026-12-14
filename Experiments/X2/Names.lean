import Experiments.X2.Defs

/-!
# X2: skeleton names (Q13)

Name resolution from one `logic def` to another, across namespaces, `open`, an import
(`Experiments.X2.Defs`), a mutual block, application to fewer arguments and local shadowing; and what the
user sees when a `logic def` body has an error.
-/

open Exp.Meta

namespace X2

/-- A plain helper: logic bodies see ordinary declarations as usual. -/
def two : N := .succ (.succ .zero)

namespace Lib
-- Same namespace, across the import.
@[logic] def double (x : N) : N := add x x

/-- info: X2.Lib.add ↦ LogicSkel.X2.Lib.add -/
#guard_msgs in #assert_skeleton add ↦ LogicSkel.X2.Lib.add
/-- info: X2.Lib.double ↦ LogicSkel.X2.Lib.double -/
#guard_msgs in #assert_skeleton double ↦ LogicSkel.X2.Lib.double
end Lib

namespace Client

-- Qualified, without `open`.
@[logic] def q : N := Lib.add Lib.coin two
/--
info: def LogicSkel.X2.Client.q : N :=
LogicSkel.X2.Lib.add LogicSkel.X2.Lib.coin two
-/
#guard_msgs in #print LogicSkel.X2.Client.q

-- With `open`.
open Lib in
@[logic] def o : N := add coin two
/--
info: def LogicSkel.X2.Client.o : N :=
LogicSkel.X2.Lib.add LogicSkel.X2.Lib.coin two
-/
#guard_msgs in #print LogicSkel.X2.Client.o

-- Applied to fewer arguments than it takes.
open Lib in
@[logic] def addTwo : N → N := add two
/--
info: def LogicSkel.X2.Client.addTwo : N → N :=
LogicSkel.X2.Lib.add two
-/
#guard_msgs in #print LogicSkel.X2.Client.addTwo

-- A local variable shadows a logic definition.
open Lib in
@[logic] def shadow (coin : N) : N := add coin coin
/--
info: def LogicSkel.X2.Client.shadow : N → N :=
fun coin => LogicSkel.X2.Lib.add coin coin
-/
#guard_msgs in #print LogicSkel.X2.Client.shadow

end Client

-- A mutual block.
mutual
  @[logic] def isEven : N → Bool
    | .zero => true
    | .succ n => isOdd n
  @[logic] def isOdd : N → Bool
    | .zero => false
    | .succ n => isEven n
end
/-- info: X2.isEven ↦ LogicSkel.X2.isEven -/
#guard_msgs in #assert_skeleton isEven ↦ LogicSkel.X2.isEven
/-- info: X2.isOdd ↦ LogicSkel.X2.isOdd -/
#guard_msgs in #assert_skeleton isOdd ↦ LogicSkel.X2.isOdd

-- The same short name at two namespace levels: the innermost wins, as in plain Lean.
@[logic] def f : N := .zero
namespace Inner
@[logic] def f : N := .succ .zero
@[logic] def g : N := f
/--
info: def LogicSkel.X2.Inner.g : N :=
LogicSkel.X2.Inner.f
-/
#guard_msgs in #print LogicSkel.X2.Inner.g
end Inner

/-! ## What the user sees on an error

Type errors, unknown names and missing cases mention only the user's names (the pretty printer
shortens skeleton names through the same open declarations). A termination failure names the
skeleton, `LogicSkel.X2.e3`. -/

/--
error: Application type mismatch: The argument
  true
has type
  Bool
but is expected to have type
  N
in the application
  Lib.add true
-/
#guard_msgs in @[logic] def e1 : N := Lib.add true .zero

/-- error: Unknown identifier `Lib.mul` -/
#guard_msgs in @[logic] def e2 : N := Lib.mul two two

/--
error: fail to show termination for
  LogicSkel.X2.e3
with errors
failed to infer structural recursion:
Not considering parameter x of LogicSkel.X2.e3:
  it is unchanged in the recursive calls
no parameters suitable for structural recursion

well-founded recursion cannot be used, `LogicSkel.X2.e3` does not take any (non-fixed) arguments
-/
#guard_msgs in @[logic] def e3 (x : N) : N := e3 x

/--
error: Missing cases:
(N.succ _)
-/
#guard_msgs in @[logic] def e4 (x : N) : N := match x with | .zero => Lib.coin

end X2
