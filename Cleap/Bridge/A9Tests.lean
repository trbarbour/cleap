import Cleap.Bridge.A8Tests

/-!
# Cleap.Bridge.A9Tests: the tests of step A9

doc/TASK-A9.md: a recursion that calls itself one below a pattern of two successors, as Fibonacci does,
is refused by name.

* **T1.** The shapes refused, each with its message; no name in them is a generated one.
* **T2.** `half`, `parity` and the rest of step A8's programs are in `A8Tests`, unchanged. Here: calls that
  look alike and are accepted.
* **T3.** What another reason stops keeps the message it had.
* **T4.** Why the general forms stay closed (F5): one bound result is not two calls, and a strict pair
  asks for more than the direct program.
-/

open Cleap Cleap.Std Cleap.Tests

set_option linter.unusedVariables false

namespace Cleap.Bridge.A9Tests

/-- A number as an argument of a lifted function. -/
def arg : Nat → N.L
  | 0 => .zero
  | k + 1 => .succ (arg k)

/-! ## T1: the shapes refused -/

/- Beside a call at `n`. -/
/--
error: logic: `Cleap.Bridge.A9Tests.fib` makes the recursive call `fib (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.fib`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def fib : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => add (fib n) (fib (.succ n))
/- Alone. -/
/--
error: logic: `Cleap.Bridge.A9Tests.alone` makes the recursive call `alone (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.alone`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def alone : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (alone (.succ n))
/- In a helper's argument, under a constructor. -/
/--
error: logic: `Cleap.Bridge.A9Tests.inArg` makes the recursive call `inArg (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.inArg`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def inArg : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (.succ (inArg (.succ n)))
/- Under a `let`, as the bound value. -/
/--
error: logic: `Cleap.Bridge.A9Tests.underLet` makes the recursive call `underLet (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.underLet`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def underLet : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let r := underLet (.succ n); add r r
/- The argument named by a `let`. -/
/--
error: logic: `Cleap.Bridge.A9Tests.letArg` makes the recursive call `letArg k` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.letArg`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def letArg : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := N.succ n; .succ (letArg k)
/- In a choice, and in a function value. -/
/--
error: logic: `Cleap.Bridge.A9Tests.inChoice` makes the recursive call `inChoice (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.inChoice`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def inChoice : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => n <|> inChoice (.succ n)
/- The call is what a `match` inspects. -/
/--
error: logic: `Cleap.Bridge.A9Tests.scrutinee` makes the recursive call `scrutinee (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.scrutinee`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def scrutinee : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => match scrutinee (.succ n) with | .zero => n | .succ k => k
/- A parameter before the recursive one, and one after it that changes. -/
/--
error: logic: `Cleap.Bridge.A9Tests.around` makes the recursive call `around a (N.succ n) (N.succ b)` in the alternative `succ (succ n), b`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.around`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def around (a : N) : N → N → N
  | .zero, b => b | .succ .zero, b => a | .succ (.succ n), b => around a (.succ n) (.succ b)
/- The whole of the inner pattern by its name: a pattern of one successor after one of two. -/
/--
error: logic: `Cleap.Bridge.A9Tests.byName` makes the recursive call `byName p` in the alternative `succ p`, where the supported argument is what the patterns of the other alternatives leave of `p`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.byName`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def byName : N → N
  | .zero => .zero | .succ .zero => .zero | .succ p => .succ (byName p)
/- The same, in a `match` on the predecessor. -/
/--
error: logic: `Cleap.Bridge.A9Tests.nested` makes the recursive call `nested m` in the alternative `succ n`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.nested`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def nested : N → N
  | .zero => .zero
  | .succ m => match m with | .zero => .zero | .succ n => .succ (nested m)
/- Two alternatives give the inner variable different names: the one in scope at the call is shown. -/
/--
error: logic: `Cleap.Bridge.A9Tests.twoNames` makes the recursive call `twoNames (N.succ n) b` in the alternative `succ (succ n), succ b`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.twoNames`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def twoNames : N → N → N
  | .succ (.succ k), .zero => k
  | .succ (.succ n), .succ b => twoNames (.succ n) b
  | _, _ => .zero
/- The inner variable has a name in another alternative only: that name is not shown. -/
/--
error: logic: `Cleap.Bridge.A9Tests.otherName` makes the recursive call `otherName p b` in the alternative `succ p, succ b`, where the supported argument is what the patterns of the other alternatives leave of `p`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.otherName`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def otherName : N → N → N
  | .succ (.succ k), .zero => k
  | .succ p, .succ b => otherName p b
  | _, _ => .zero
/- A pattern of three successors: a call one below it, and one two below it. -/
/--
error: logic: `Cleap.Bridge.A9Tests.three` makes the recursive call `three (N.succ (N.succ n))` in the alternative `succ (succ (succ n))`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.three`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def three : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ .zero) => .zero
  | .succ (.succ (.succ n)) => three (.succ (.succ n))
/--
error: logic: `Cleap.Bridge.A9Tests.threeTwo` makes the recursive call `threeTwo (N.succ n)` in the alternative `succ (succ (succ n))`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.threeTwo`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def threeTwo : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ .zero) => .zero
  | .succ (.succ (.succ n)) => threeTwo (.succ n)
/- In a `mutual` block: the call is of the other function. -/
/--
error: logic: `Cleap.Bridge.A9Tests.ev` makes the recursive call `od (N.succ n)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.ev`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
mutual
@[logic] def ev : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => od (.succ n)
@[logic] def od : N → N
  | .zero => .zero | .succ n => ev n
end

/-- A refusal leaves nothing: the name is free, and a definition under it is lifted. -/
@[logic] def fib : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => .succ (fib n)
#guard answersAre (fib.L 8 (arg 5)) [n 3]

/- Without the origins of the binders (a test option) the message has no name to show, and shows no
generated one. -/
/--
error: logic: `Cleap.Bridge.A9Tests.erased` calls `Cleap.Bridge.A9Tests.erased` on an argument with fewer successors taken off than its pattern takes off, and only the innermost variable of the pattern is supported there. Lean accepts the recursion of `Cleap.Bridge.A9Tests.erased`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
set_option cleap.test.eraseOrigins true in
@[logic] def erased : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (erased (.succ n))

/-! ## T2: accepted as before -/

/-- `succ n` in another place than the recursive one. -/
@[logic] def elsewhere : N → N → N
  | .zero, b => b | .succ .zero, b => b | .succ (.succ n), b => elsewhere n (.succ n)
#guard answersAre (elsewhere.L 9 (arg 4) (arg 0)) [n 1]
/-- One successor taken off, and the predecessor inspected beside the call. -/
@[logic] def beside : N → N
  | .zero => .zero | .succ m => add (beside m) (match m with | .zero => .zero | .succ n => .succ .zero)
#guard answersAre (beside.L 9 (arg 4)) [n 3]
/-- The innermost of three. -/
@[logic] def third : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ .zero) => .zero
  | .succ (.succ (.succ n)) => .succ (third n)
#guard answersAre (third.L 9 (arg 7)) [n 2]

/-! ## T3: another reason, the message it had

Lean's message goes on with advice that the repository's keyword check forbids in a source, so only its
head is pinned. -/

/-- Elaborate the command, undo it, and report the first two lines of each message it logs. -/
elab "#message_heads " c:command : command => do
  let s ← get
  modify ({ · with messages := {} })
  Lean.Elab.Command.elabCommandTopLevel c
  let msgs := (← get).messages.toList
  set s
  for m in msgs do
    let text ← m.data.toString
    Lean.logInfo ("\n".intercalate ((text.splitOn "\n").take 2))

/- A recursion that doesn't shrink: Lean refuses the source. -/
/--
info: fail to show termination for
  Cleap.Bridge.A9Tests.grow
-/
#guard_msgs in
#message_heads @[logic] def grow : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => grow (.succ (.succ n))
/-! An inner `match` that isn't the whole of its alternative, and the same shape on lists, kept Lean's message
at step A9. Since step A10 the lifter says what they lack (`A10Tests`). -/

/--
error: logic: `Cleap.Bridge.A9Tests.inner` makes the recursive call `inner n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.inner`; the present translation has no justification for a call of this shape. The match stands under the constructor `succ`, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def inner : N → N
  | .zero => .zero | .succ m => .succ (match m with | .zero => .zero | .succ n => inner n)
/--
error: logic: `Cleap.Bridge.A9Tests.innerShort` makes the recursive call `innerShort (N.succ n)`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.innerShort`; the present translation has no justification for a call of this shape. The match stands under the constructor `succ`, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def innerShort : N → N
  | .zero => .zero | .succ m => .succ (match m with | .zero => .zero | .succ n => innerShort (.succ n))
/--
error: logic: `Cleap.Bridge.A9Tests.adjacent` makes the recursive call `adjacent (y :: r)` in the alternative `x :: y :: r`, where the supported argument is `r`. Lean accepts the recursion of `Cleap.Bridge.A9Tests.adjacent`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def adjacent : List N → N
  | [] => .zero | [x] => x | x :: y :: r => adjacent (y :: r)
/- Another refusal of the lifter in the same definition comes first, as it did. -/
/--
error: logic: `Prod.fst` is lifted only as an `atom!` operand applied to a variable: projection is an atom operand only (step P11); open the pair with `match` to use its fields elsewhere
-/
#guard_msgs in
@[logic] def twoFaults : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => (N.zero, twoFaults (.succ n)).1

/-! ## T4: why the general forms stay closed (F5) -/

@[logic] def coin : N := N.zero <|> N.succ N.zero

/-- Fibonacci at three with `coin` at one, each call evaluated by itself:
`fib 3 = fib 2 + fib 1` and `fib 2 = fib 1 + fib 0`. -/
@[logic] def calls3 : N := add (add coin N.zero) coin
/-- The same with adjacent results computed together: `fib 1` is one value. -/
@[logic] def pair3 : N := let one := coin; add (add one N.zero) one
#guard answersAre (calls3.L 8 []) [n 0, n 1, n 1, n 2]
#guard answersAre (pair3.L 8 []) [n 0, n 2]

/-- Two calls at one argument, by recursions the lifter accepts: the step allocates nothing, the base
does. -/
@[logic] def twoCalls : N → N
  | .zero => coin | .succ n => add (twoCalls n) (twoCalls n)
@[logic] def oneCall : N → N
  | .zero => coin | .succ n => let r := oneCall n; add r r
#guard answersAre (twoCalls.L 8 [] (arg 1)) [n 0, n 1, n 1, n 2]
#guard answersAre (oneCall.L 8 [] (arg 1)) [n 0, n 2]

/-- A recursion by two whose value at one fails, and which doesn't ask for it at two. -/
@[logic] def direct : N → N
  | .zero => .zero | .succ .zero => failed | .succ (.succ n) => direct n
/-- Asks for the whole of `x`, then gives `y`. -/
@[logic] def after : N → N → N
  | .zero, y => y | .succ x, y => after x y
/-- The adjacent results at `n` and `n + 1`; the first is given once both are known. -/
@[logic] def strictPair : N → N × N → N
  | .zero, (a, b) => after b a | .succ n, (a, b) => strictPair n (b, a)
/-- The same, with the second left alone. -/
@[logic] def lazyPair : N → N × N → N
  | .zero, (a, b) => a | .succ n, (a, b) => lazyPair n (b, a)
@[logic] def strict2 : N := strictPair (.succ (.succ .zero)) (.zero, failed)
@[logic] def lazy2 : N := lazyPair (.succ (.succ .zero)) (.zero, failed)
#guard answersAre (direct.L 8 (arg 2)) [n 0]
#guard answersAre (strict2.L 8) ([] : List N)
#guard answersAre (lazy2.L 8) [n 0]

/-! ### A criterion under which the law holds

A lifted function that takes no supply allocates nothing in its own group, and neither does what it calls
there: its result is a function of its fuel and arguments. Two calls of it on the same variables, in one
body, are then one term, whatever choices the values of the variables carry. Two conditions are needed
besides: the arguments allocate nothing (`argCalls`), and neither they nor the result are functions, since
an application of the result allocates (`Tests.Boundaries.separateForward`). -/

@[logic] def pureCalls : N → N
  | .zero => .succ .zero | .succ n => add (pureCalls n) (pureCalls n)
@[logic] def pureOnce : N → N
  | .zero => .succ .zero | .succ n => let r := pureOnce n; add r r
/-- Binding the result once is the two calls, by computation. -/
example (k : N.L → N.L) (lvl : Nat) (x : N.L) : pureOnce.G k lvl (.succ x) =
    add.L lvl (pureOnce.G k lvl x) (pureOnce.G k lvl x) := rfl
example (k : N.L → N.L) (lvl : Nat) (x : N.L) : pureCalls.G k lvl (.succ x) =
    add.L lvl (pureCalls.G k lvl x) (pureCalls.G k lvl x) := rfl

/-- Takes no supply, and is called twice on one expression that chooses. -/
@[logic] def same : N → N := fun x => x
@[logic] def argCalls : N := add (same coin) (same coin)
@[logic] def argOnce : N := let r := same coin; add r r
#guard answersAre (argCalls.L 8 []) [n 0, n 1, n 1, n 2]
#guard answersAre (argOnce.L 8 []) [n 0, n 2]

end Cleap.Bridge.A9Tests
