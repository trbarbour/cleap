import Cleap.Bridge.V18Lams
import Cleap.Tests.RegressCore

/-!
# Cleap.Bridge.V22Lams: calls that return functions (step V22.1, T1)

doc/TASK-V22.md T1. Lifted here so that the audit checks them; `Cleap.Bridge.V22Tests` reads the
identities of the functions their calls return.

* `pass f := f` returns its argument; `passTwice` returns it through a call; `keep x` makes a
  closure over a choice at each call.
* `oneArgument`: two calls of `pass` given one function. `twoArguments`: given two.
* `oneResult`: one call's result used twice. `twoClosures`: two calls of `keep`.
* `prefixed`: an under-applied call, with its captured argument, passed twice.
* `zipShared`, `zipSeparate` (T2): `List.zipWith` on one list with a choice, given twice, and on two.
* `chained`: two calls of `passTwice`, given two functions.
-/

namespace Cleap.Bridge.V22Lams

open Cleap.Std (N)

/-- Returns its argument. -/
@[logic] def pass (f : N → N) : N → N := f

/-- Returns its argument, through a call. -/
@[logic] def passTwice (f : N → N) : N → N := pass f

/-- Makes a closure over a choice drawn at the call. -/
@[logic] def keep (x : N) : N → N := let c := x <|> N.zero; fun _ => c

/-- A choice between two arguments. -/
@[logic] def either (x y : N) : N := x <|> y

/-- Two calls that return one argument. -/
@[logic] def oneArgument (a : N) : N × N :=
  let g := fun (y : N) => y <|> N.zero
  (pass g a, pass g N.zero)

/-- Two calls that return two arguments. -/
@[logic] def twoArguments (a : N) : N × N :=
  let g := fun (y : N) => y <|> N.zero
  let k := fun (y : N) => N.succ y <|> N.zero
  (pass g a, pass k a)

/-- One call's result, used twice. -/
@[logic] def oneResult (a : N) : N × N :=
  let r := keep a
  (r a, r N.zero)

/-- Two calls, each of which makes a closure over its own choice. -/
@[logic] def twoClosures (a : N) : N × N :=
  (keep a a, keep a N.zero)

/-- An under-applied call with its captured argument, returned by two calls. -/
@[logic] def prefixed (a : N) : N × N :=
  let p := either a
  (pass p a, pass p N.zero)

/-- Two calls through a chain, given two functions; one is the unit's parameter. -/
@[logic] def chained (f : N → N) (a : N) : N × N :=
  let g := fun (y : N) => y <|> N.zero
  (passTwice g a, passTwice f a)

/-- One list, a choice of two, zipped with itself: the choice is one. -/
@[logic] def zipShared : List N :=
  let xs := [N.zero] <|> [N.zero, N.succ N.zero]
  List.zipWith either xs xs

/-- The same two lists, each its own choice. -/
@[logic] def zipSeparate : List N :=
  List.zipWith either ([N.zero] <|> [N.zero, N.succ N.zero]) ([N.zero] <|> [N.zero, N.succ N.zero])

end Cleap.Bridge.V22Lams
