import Cleap.Bridge.V10Tests

/-!
# Cleap.Bridge.V18Lams: lifted lambdas the validator must number as the lifter does (step V18)

Fixtures from the review of PR 254, lifted here so that the audit checks them:

* `useTwoArg`: a lambda of two arguments, `fun x y => x <|> y`. The lifter takes one record for it
  and emits a supply binder before each argument, drawing the body's sites from the last; the
  validator reads the group as one lambda.
* `useComposed`: an under-applied call whose given argument is itself a lambda. The argument is
  bound by `let` before the closure, and the lifter numbers the two lambdas in that order, the
  order in which the validator reads them.

* `useCtorClosure`: an under-applied constructor beside a lambda; the constructor's closure is a
  recorded lambda too, with an empty summary.

* `retShared`: a lambda returned after a shared choice (the choice outside it, read inside).
* `chooseParams`, `chooseLets` (step V19): a choice between locals naming function values.
* `letInLet` (step V19): a `let`-bound value that is a `let` ending in a bare local.
* `aliasParam`, `letRedex` (step V19): an alias of a parameter; a `let` bound to a redex.
* `choicePartial`, `retUnderLet`, `useRetUnderLet` (step V19): a partially applied choice of
  functions; a returned call under a `let` it uses.
* `rnA`, `rnB` (step V19): a mutual group, a lambda in each unit; lambda numbering across units.
* `rcA`, `rcB` (step V20.0, W1): the same, with a direct and a choice receiver in the second unit.

`V18Tests` validates them and checks their emitted standalone lambdas.
-/

namespace Cleap.Bridge.V18Lams

open Cleap.Std (N)
open Cleap.Bridge.V10Tests

/-- A function of two arguments, applied. -/
@[logic] def apply2 (f : N → N → N) (a b : N) : N := f a b

/-- A lambda of two arguments with a choice in its body. -/
@[logic] def useTwoArg (a : N) : N := apply2 (fun x y => x <|> y) a a

/-- Applies `g`. -/
@[logic] def compose (g : N → N) (x : N) : N := g x

/-- `compose` partially applied to a lambda, handed to `twiceF`. -/
@[logic] def useComposed (a : N) : N := twiceF (compose (fun y => y <|> N.zero)) a

/-- A constructor under-applied (`N.succ`, a closure with no use of its own) beside a lambda with
a choice: both are recorded lambdas, numbered in reading order. -/
@[logic] def useCtorClosure (x : N) : N := twiceF N.succ (twiceF (fun y => y <|> N.zero) x)

/-- A function value returned after a shared choice: the choice is drawn once, at the unit's
supply, and the returned lambda only reads it. -/
@[logic] def retShared (x : N) : N → N := let c := x <|> N.zero; fun _ => c

#guard_msgs(drop info) in
#logic_summary retShared

#guard_msgs(drop info) in
#logic_summary useCtorClosure

#guard_msgs(drop info) in
#logic_summary useTwoArg

#guard_msgs(drop info) in
#logic_summary useComposed

-- Step V19 (P6 test in `V19Tests`): `apply2`'s summary, a parameter used at two arrows.
#guard_msgs(drop info) in
#logic_summary apply2

-- Step V19 (review of PR 275): a mutual group whose first unit has a lambda, so the second
-- unit's `let`-bound lambda is the lift run's second (`V19Tests`).
mutual
@[logic] def rnA (x : N) : N := match x with
  | .zero => twiceF (fun y => y <|> N.zero) N.zero
  | .succ m => rnB m
@[logic] def rnB (x : N) : N := match x with
  | .zero => let g := fun (y : N) => y <|> N.succ N.zero; g N.zero
  | .succ m => rnA m
end

-- Step V20.0 (W1): a mutual group whose first unit has a lambda and whose second unit hands
-- supplies to a `let`-bound lambda directly and to a choice between it and a second lambda
-- (`V19Tests` swaps the receivers' lambda references and the scopes' indices).
mutual
@[logic] def rcA (x : N) : N := match x with
  | .zero => twiceF (fun y => y <|> N.zero) N.zero
  | .succ m => rcB m
@[logic] def rcB (x : N) : N := match x with
  | .zero =>
    let g := fun (y : N) => y <|> N.succ N.zero
    let k := g <|> fun (y : N) => N.succ y
    k (g N.zero)
  | .succ m => rcA m
end

-- Step V19 (review of PR 275): a choice between function values that are locals, not lambdas:
-- two parameters, and two `let`-bound lambdas.
@[logic] def chooseParams (f g : N → N) : N := let h := f <|> g; h N.zero
@[logic] def chooseLets (x : N) : N :=
  let f := fun (y : N) => y <|> N.zero
  let g := fun (y : N) => N.succ y
  let h := f <|> g
  h x

-- Step V19 (review of PR 275): a `let` whose value is a `let` ending in a bare local.
@[logic] def letInLet (x : N) : N :=
  let h := (let g := fun (y : N) => y <|> N.zero; g)
  h x

-- Step V19 (review of PR 275): an alias of a parameter, and a `let` bound to a beta-redex whose
-- body is a lambda.
@[logic] def aliasParam (f : N → N) : N := let h := f; h N.zero
@[logic] def letRedex (z : N) : N :=
  let h := (fun (x : N) => fun (y : N) => y <|> x) z
  h N.zero

-- Step V19 (review of PR 275): a choice between curried functions, partially applied and bound;
-- and a returned call under a `let` the call uses.
@[logic] def choicePartial (z : N) : N :=
  let h := ((fun (x y : N) => x <|> y) <|> (fun (_ y : N) => y)) z
  h N.zero
@[logic] def retUnderLet (x : N) : N → N := let a := x <|> N.zero; retShared a
@[logic] def useRetUnderLet (x : N) : N := retUnderLet x N.zero

-- Step V19 (review of PR 275): `retShared` applied to its argument, bound, and run twice: the
-- record a captured-supply mutant is compared with (`V19Tests.mutCaptureRet`).
@[logic] def useRetShared (x : N) : N × N := let h := retShared x; (h x, h x)

end Cleap.Bridge.V18Lams
