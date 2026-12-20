import Cleap.Tests.NamesDefs
open Cleap.Std (N)

/-!
# Cleap.Tests.Names: name resolution through stubs (TASK-3y Y3; D6, Q13)

While a logic body is elaborated, every visible logic definition has a temporary stub at its
public name, so Lean's own resolution applies. Each case checks which skeleton a reference was
renamed to (`#logic_source`), and where a plain-Lean control exists, that plain Lean resolves
the same name the same way.
-/

namespace Cleap.Tests.Names

open Cleap.Tests

/-- A helper used by the bodies below. A plain definition would be tier 2 (D20). -/
@[logic] def two : N := .succ (.succ .zero)

/-! ## Across a module, qualified, with `open`, application to fewer arguments -/

namespace Client
@[logic] def q : N := Lib.add Lib.coin two
/--
info: LogicSkel.Cleap.Tests.Names.Client.q :=
LogicSkel.Cleap.Tests.Names.Lib.add LogicSkel.Cleap.Tests.Names.Lib.coin LogicSkel.Cleap.Tests.Names.two
-/
#guard_msgs in #logic_source q

open Lib in
@[logic] def o : N := add coin two
/--
info: LogicSkel.Cleap.Tests.Names.Client.o :=
LogicSkel.Cleap.Tests.Names.Lib.add LogicSkel.Cleap.Tests.Names.Lib.coin LogicSkel.Cleap.Tests.Names.two
-/
#guard_msgs in #logic_source o

open Lib in
@[logic] def addTwo : N → N := add two
/--
info: LogicSkel.Cleap.Tests.Names.Client.addTwo :=
LogicSkel.Cleap.Tests.Names.Lib.add LogicSkel.Cleap.Tests.Names.two
-/
#guard_msgs in #logic_source addTwo
-- `add two` binds `two` and returns a function value, which takes a supply (D27).
#guard answersAre (addTwo.L 3 [] (Cleap.Lifted.embed (n 1))) [n 3]

-- A local variable shadows a logic definition.
open Lib in
@[logic] def shadow (coin : N) : N := add coin coin
/--
info: LogicSkel.Cleap.Tests.Names.Client.shadow :=
fun coin => LogicSkel.Cleap.Tests.Names.Lib.add coin coin
-/
#guard_msgs in #logic_source shadow
end Client

/-! ## Recursion, direct and through a mutual group -/

mutual
  @[logic] def isEven : N → Bool
    | .zero => true
    | .succ m => isOdd m
  @[logic] def isOdd : N → Bool
    | .zero => false
    | .succ m => isEven m
end
#guard answersAre (isEven.L 5 (Cleap.Lifted.embed (n 3))) [false]
#guard answersAre (isOdd.L 5 (Cleap.Lifted.embed (n 3))) [true]

/-! ## The same short name at two namespace levels: the innermost wins -/

@[logic] def f : N := .zero
namespace Inner
@[logic] def f : N := .succ .zero
@[logic] def g : N := f
/--
info: LogicSkel.Cleap.Tests.Names.Inner.g :=
LogicSkel.Cleap.Tests.Names.Inner.f
-/
#guard_msgs in #logic_source g
end Inner

/-! ## A logic definition named like a root declaration (REPORT-3x finding 3)

Inside `Neg`, plain Lean resolves `not` to `Neg.not` rather than the root `not`. With stubs,
logic code does the same. In step 3x this was ambiguous. -/

namespace Neg
@[logic] def not : Bool → Bool
  | true => false
  | false => true
@[logic] def useNot (b : Bool) : Bool := not b
/--
info: LogicSkel.Cleap.Tests.Names.Neg.useNot :=
fun b => LogicSkel.Cleap.Tests.Names.Neg.not b
-/
#guard_msgs in #logic_source useNot
#guard answersAre (useNot.L 2 .true) [false]
end Neg

namespace PlainNeg
def not : Bool → Bool
  | true => false
  | false => true
def useNot (b : Bool) : Bool := not b
set_option pp.fullNames true in
/--
info: def Cleap.Tests.Names.PlainNeg.useNot : Bool → Bool :=
fun b => Cleap.Tests.Names.PlainNeg.not b
-/
#guard_msgs in #print useNot
end PlainNeg

/-! ## An alias

`export` makes `Ali.h` visible as `h` in the namespace `Names`. A logic definition `Names.Al.h`
is preferred inside `Al`, as plain Lean prefers an inner declaration over an alias. -/

namespace Ali
def h : N := .zero
end Ali
export Ali (h)
namespace Al
@[logic] def h : N := .succ .zero
@[logic] def useH : N := h
/--
info: LogicSkel.Cleap.Tests.Names.Al.useH :=
LogicSkel.Cleap.Tests.Names.Al.h
-/
#guard_msgs in #logic_source useH
end Al
namespace PlainAl
def h : N := .succ .zero
def useH : N := h
set_option pp.fullNames true in
/--
info: def Cleap.Tests.Names.PlainAl.useH : Cleap.Std.N :=
Cleap.Tests.Names.PlainAl.h
-/
#guard_msgs in #print useH
end PlainAl

/-! ## A plain declaration with the same short name in the current namespace

Inside `Client2`, with `Lib` open, plain Lean resolves `add` to the plain `Client2.add`, and
logic code does the same (here a type error, since the plain `add` takes `Bool`s, as the
message says with the user's names). -/

namespace Client2
def add (a _ : Bool) : Bool := a
open Lib in
/--
error: Application type mismatch: The argument
  coin
has type
  N
but is expected to have type
  Bool
in the application
  add coin
-/
#guard_msgs in @[logic] def bad : N := add coin coin
end Client2

/-! ## Messages show the user's names, including termination errors -/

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
  Cleap.Tests.Names.e3
with errors
failed to infer structural recursion:
Not considering parameter x of Cleap.Tests.Names.e3:
  it is unchanged in the recursive calls
no parameters suitable for structural recursion

well-founded recursion cannot be used, `Cleap.Tests.Names.e3` does not take any (non-fixed) arguments
-/
#guard_msgs in @[logic] def e3 (x : N) : N := e3 x

/--
error: Missing cases:
(N.succ _)
-/
#guard_msgs in @[logic] def e4 (x : N) : N := match x with | .zero => Lib.coin

end Cleap.Tests.Names
