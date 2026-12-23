import Cleap.Std.Add
import Cleap.Tests.Basic

/-!
# Cleap.Bridge.A10Tests: the tests of step A10

doc/TASK-A10.md: refusals in the user's words, for a recursion over a list and for a match inside a branch.

* **T1.** A list: a call at the rest with an element put back, and at a list built anew.
* **T2.** A tree has two recursive fields: the message is the one it had.
* **T3.** A match inside a branch: the part that the generated level doesn't have, and what to write
  instead only where that asks for nothing more than the program does.
* **T4.** A supported part under another name.
* **T5.** The refusals of step A9 are in `A9Tests`, unchanged.
* **Z6.** Beside each group, programs of the same look that are accepted, as before.
-/

open Cleap Cleap.Std Cleap.Tests

set_option linter.unusedVariables false

namespace Cleap.Bridge.A10Tests

/-- A number as an argument of a lifted function. -/
def arg : Nat → N.L
  | 0 => .zero
  | k + 1 => .succ (arg k)

/-- Elaborate the command, undo it, and report its messages without Lean's lines of advice, whose words the
repository's keyword check forbids in a source. -/
elab "#message " c:command : command => do
  let s ← get
  modify ({ · with messages := {} })
  Lean.Elab.Command.elabCommandTopLevel c
  let msgs := (← get).messages.toList
  set s
  for m in msgs do
    let lines := (← m.data.toString).splitOn "\n"
    Lean.logInfo ("\n".intercalate (lines.filter fun l => !l.startsWith "  - Use"))

/-! ## T1: lists -/

/- A call at the rest, and one with the element before it put back. -/
/--
error: logic: `Cleap.Bridge.A10Tests.adjacent` makes the recursive call `adjacent (y :: r)` in the alternative `x :: y :: r`, where the supported argument is `r`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.adjacent`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def adjacent : List N → N
  | [] => .zero | [x] => x | x :: y :: r => add (adjacent r) (adjacent (y :: r))
/- Elements of another type, and a parameter before. -/
/--
error: logic: `Cleap.Bridge.A10Tests.bits` makes the recursive call `bits a (y :: r)` in the alternative `x :: y :: r`, where the supported argument is `r`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.bits`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def bits (a : Bool) : List Bool → Bool
  | [] => a | [x] => x | x :: y :: r => bits a (y :: r)
/- The element is a pattern too: it is the same element. -/
/--
error: logic: `Cleap.Bridge.A10Tests.evens` makes the recursive call `evens (N.succ y :: r)` in the alternative `x :: succ y :: r`, where the supported argument is `r`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.evens`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def evens : List N → N
  | [] => .zero | [x] => x | x :: .zero :: r => .zero | x :: .succ y :: r => evens (.succ y :: r)
/- The rest under a name of its own. -/
/--
error: logic: `Cleap.Bridge.A10Tests.named` makes the recursive call `named t` in the alternative `x :: y :: r`, where the supported argument is `r`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.named`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def named : List N → N
  | [] => .zero | [x] => x | x :: y :: r => let t := y :: r; named t
/- The rest by the name that the last alternative gives it. -/
/--
error: logic: `Cleap.Bridge.A10Tests.rest` makes the recursive call `rest r` in the alternative `x :: r`, where the supported argument is what the patterns of the other alternatives leave of `r`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.rest`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def rest : List N → N
  | [] => .zero | [x] => x | x :: r => rest r
/- The other element: a list built anew, which is no part of the argument. -/
/--
error: logic: `Cleap.Bridge.A10Tests.otherHead` is not structurally recursive; a logic definition must be (L3, D3). `Cleap.Bridge.A10Tests.otherHead` makes the recursive call `otherHead (x :: r)` in the alternative `x :: y :: r`: the argument is built anew there, and isn't the part `y :: r` of the pattern
-/
#guard_msgs in
@[logic] def otherHead : List N → N
  | [] => .zero | [x] => x | x :: y :: r => otherHead (x :: r)
/- The same with elements of another type. -/
/--
error: logic: `Cleap.Bridge.A10Tests.otherBit` is not structurally recursive; a logic definition must be (L3, D3). `Cleap.Bridge.A10Tests.otherBit` makes the recursive call `otherBit (x :: r)` in the alternative `x :: y :: r`: the argument is built anew there, and isn't the part `y :: r` of the pattern
-/
#guard_msgs in
@[logic] def otherBit : List Bool → Bool
  | [] => true | [x] => x | x :: y :: r => match y with | true => otherBit (x :: r) | false => otherBit r

/-- The rest alone. -/
@[logic] def pairs : List N → N
  | [] => .zero | [x] => x | x :: y :: r => add y (pairs r)
#guard answersAre (pairs.L 8 (.cons (arg 5) (.cons (arg 1) (.cons (arg 2) .nil)))) [n 3]

/-! ## T2: a tree -/

/-- Two recursive fields. -/
inductive Tree where
  | leaf
  | node (l : Tree) (v : N) (r : Tree)
  deriving Lifted

/- The left part put back together: Lean's message. -/
/--
info: fail to show termination for
  Cleap.Bridge.A10Tests.leftmost.G
with errors
failed to infer structural recursion:
Not considering parameter #1 of Cleap.Bridge.A10Tests.leftmost.G:
  it is unchanged in the recursive calls
Not considering parameter #2 of Cleap.Bridge.A10Tests.leftmost.G:
  it is unchanged in the recursive calls
Cannot use parameter #3:
  failed to eliminate recursive application
    G k✝ lvl✝ (l_3.node v_3 r_3)


failed to prove termination, possible solutions:
l_2 : Tree.L
v_2 : Std.N.L
r_2 l_3 : Tree.L
v_3 : Std.N.L
r_3 : Tree.L
⊢ 1 + sizeOf l_3 + sizeOf v_3 + sizeOf r_3 < 1 + sizeOf l_2 + sizeOf v_2 + sizeOf r_2
-/
#guard_msgs in
#message @[logic] def leftmost : Tree → N
  | .leaf => .zero | .node .leaf v r => v | .node (.node a w b) v r => leftmost (.node a w b)
/- A match inside a branch. -/
/--
info: fail to show termination for
  Cleap.Bridge.A10Tests.second.G
with errors
failed to infer structural recursion:
Not considering parameter #1 of Cleap.Bridge.A10Tests.second.G:
  it is unchanged in the recursive calls
Not considering parameter #2 of Cleap.Bridge.A10Tests.second.G:
  it is unchanged in the recursive calls
Cannot use parameter #3:
  failed to eliminate recursive application
    G k✝ lvl✝ l_2


failed to prove termination, possible solutions:
l_1 : Tree.L
v_1 : Std.N.L
r_1 l_2 : Tree.L
⊢ sizeOf l_2 < 1 + sizeOf l_1 + sizeOf v_1 + sizeOf r_1
-/
#guard_msgs in
#message @[logic] def second : Tree → N
  | .leaf => .zero | .node l v r => .succ (match l with | .leaf => .zero | .node a w b => second a)

/-- Each part. -/
@[logic] def size : Tree → N
  | .leaf => .zero | .node l v r => .succ (add (size l) (size r))

/-! ## T3: a match inside a branch -/

/- Fibonacci with the second pattern in a match inside the branch: the match is read whenever the branch
is, so its pattern can be written in the definition's own. The other call would then be one below. -/
/--
error: logic: `Cleap.Bridge.A10Tests.fib` makes the recursive call `fib n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.fib`; the present translation has no justification for a call of this shape. Take `m` apart in the definition's own pattern: `n` is supported there. The call `fib m` would then be refused, since it would not be at the innermost part.
-/
#guard_msgs in
@[logic] def fib : N → N
  | .zero => .zero
  | .succ m => let r := fib m; match m with
    | .zero => .succ .zero
    | .succ n => add (fib n) r
/- Without the other call. -/
/--
error: logic: `Cleap.Bridge.A10Tests.tail` makes the recursive call `tail n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.tail`; the present translation has no justification for a call of this shape. Take `m` apart in the definition's own pattern: `n` is supported there.
-/
#guard_msgs in
@[logic] def tail : N → N
  | .zero => .zero | .succ m => let r := add m m; match m with | .zero => r | .succ n => add r (tail n)

/-- As the message says to write it. -/
@[logic] def tail' : N → N
  | .zero => .zero | .succ .zero => add .zero .zero
  | .succ (.succ n) => let r := add (.succ n) (.succ n); add r (tail' n)
#guard answersAre (tail'.L 12 (arg 4)) [n 8]

/- What another match reads first. -/
/--
error: logic: `Cleap.Bridge.A10Tests.scrutinee` makes the recursive call `scrutinee n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.scrutinee`; the present translation has no justification for a call of this shape. Take `m` apart in the definition's own pattern: `n` is supported there.
-/
#guard_msgs in
@[logic] def scrutinee : N → N
  | .zero => .zero
  | .succ m => match (match m with | .zero => N.zero | .succ n => scrutinee n) with | .zero => m | .succ k => k
/- Two matches, one in the other. -/
/--
error: logic: `Cleap.Bridge.A10Tests.twice` makes the recursive call `twice p`, and `p` is taken off `n` by a match inside the alternative `succ n`. The generated level for that alternative doesn't have `p`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.twice`; the present translation has no justification for a call of this shape. Take `n` apart in the definition's own pattern: `p` is supported there.
-/
#guard_msgs in
@[logic] def twice : N → N
  | .zero => .zero
  | .succ m => let r := m; match m with
    | .zero => r
    | .succ n => let q := n; match n with | .zero => q | .succ p => add r (twice p)
/- Under a constructor whose field may not be read: no suggestion. -/
/--
error: logic: `Cleap.Bridge.A10Tests.under` makes the recursive call `under n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.under`; the present translation has no justification for a call of this shape. The match stands under the constructor `succ`, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def under : N → N
  | .zero => .zero | .succ m => .succ (match m with | .zero => .zero | .succ n => under n)
/- In an argument, and in an alternative of a choice. -/
/--
error: logic: `Cleap.Bridge.A10Tests.inArg` makes the recursive call `inArg n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.inArg`; the present translation has no justification for a call of this shape. The match stands in an argument of `add`, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def inArg : N → N
  | .zero => .zero | .succ m => add m (match m with | .zero => .zero | .succ n => inArg n)
/--
error: logic: `Cleap.Bridge.A10Tests.inChoice` makes the recursive call `inChoice n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.inChoice`; the present translation has no justification for a call of this shape. The match stands in an alternative of a choice, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def inChoice : N → N
  | .zero => .zero | .succ m => m <|> (match m with | .zero => .zero | .succ n => inChoice n)
/- On several values, and in one alternative of another match. -/
/--
error: logic: `Cleap.Bridge.A10Tests.several` makes the recursive call `several n c`, and `n` is taken off `m` by a match inside the alternative `succ m, b`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.several`; the present translation has no justification for a call of this shape. The match is on several values, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def several : N → N → N
  | .zero, b => b
  | .succ m, b => let r := m; match b, m with
    | .zero, _ => r
    | .succ c, .zero => c
    | .succ c, .succ n => several n c
/--
error: logic: `Cleap.Bridge.A10Tests.nested` makes the recursive call `nested n c`, and `n` is taken off `m` by a match inside the alternative `succ m, b`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.nested`; the present translation has no justification for a call of this shape. The match stands in one alternative of another match, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
@[logic] def nested : N → N → N
  | .zero, b => b
  | .succ m, b => let r := m; match b with
    | .zero => r
    | .succ c => match m with | .zero => c | .succ n => nested n c
/- The part with its constructor put back, and a part that other alternatives take further apart: a single
pattern would not serve them. -/
/--
error: logic: `Cleap.Bridge.A10Tests.putBack` makes the recursive call `putBack (N.succ n)`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.putBack`; the present translation has no justification for a call of this shape. To take `m` apart in the definition's own pattern would not be enough: the call would still not be at the innermost part.
-/
#guard_msgs in
@[logic] def putBack : N → N
  | .zero => .zero | .succ m => let r := m; match m with | .zero => r | .succ n => putBack (.succ n)
/--
error: logic: `Cleap.Bridge.A10Tests.further` makes the recursive call `further p`, and `p` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `p`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.further`; the present translation has no justification for a call of this shape. To take `m` apart in the definition's own pattern would not be enough: the call would still not be at the innermost part.
-/
#guard_msgs in
@[logic] def further : N → N
  | .zero => .zero
  | .succ m => let r := m; match m with | .zero => r | .succ .zero => r | .succ p => further p
/- A call at what the match takes apart. -/
/--
error: logic: `Cleap.Bridge.A10Tests.matched` makes the recursive call `matched m` inside a match on `m` that isn't part of the definition's own pattern. There the translation has `m` in terms of `n`, and the generated level doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.matched`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def matched : N → N
  | .zero => .zero | .succ m => add m (match m with | .zero => .zero | .succ n => matched m)
/- A list, and a `mutual` block. -/
/--
error: logic: `Cleap.Bridge.A10Tests.everyOther` makes the recursive call `everyOther s`, and `s` is taken off `r` by a match inside the alternative `x :: r`. The generated level for that alternative doesn't have `s`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.everyOther`; the present translation has no justification for a call of this shape. The match stands in an argument of `add`, so it may never read `r`; a pattern that takes `r` apart would always read it.
-/
#guard_msgs in
@[logic] def everyOther : List N → N
  | [] => .zero | x :: r => add x (match r with | [] => .zero | y :: s => everyOther s)
/--
error: logic: `Cleap.Bridge.A10Tests.ev` makes the recursive call `od n`, and `n` is taken off `m` by a match inside the alternative `succ m`. The generated level for that alternative doesn't have `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.ev`; the present translation has no justification for a call of this shape. The match stands under the constructor `succ`, so it may never read `m`; a pattern that takes `m` apart would always read it.
-/
#guard_msgs in
mutual
@[logic] def ev : N → N
  | .zero => .zero | .succ m => .succ (match m with | .zero => .zero | .succ n => od n)
@[logic] def od : N → N
  | .zero => .zero | .succ n => ev n
end

/-- The match inside the branch without a recursive call, under a constructor. -/
@[logic] def lazy : N → N
  | .zero => .zero | .succ m => .succ (match m with | .zero => .zero | .succ n => n)
/-- The two patterns in one: the predecessor is asked for each time. -/
@[logic] def eager : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => .succ n
/-- Reads the outermost constructor only. -/
@[logic] def positive : N → N
  | .zero => .zero | .succ _ => .succ .zero
@[logic] def lazyQ : N := positive (lazy (.succ failed))
@[logic] def eagerQ : N := positive (eager (.succ failed))
#guard answersAre (lazyQ.L 8) [n 1]
#guard answersAre (eagerQ.L 8) ([] : List N)

/-- A refusal leaves nothing: the name is free. -/
@[logic] def under : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => .succ (under n)
#guard answersAre (under.L 8 (arg 5)) [n 3]

/-! ## T4: another name -/

/-- One pattern deep, with one name and with two: accepted, as without them. -/
@[logic] def one : N → N
  | .zero => .zero | .succ n => let k := n; .succ (one k)
@[logic] def oneTwo : N → N
  | .zero => .zero | .succ n => let k := n; let j := k; .succ (oneTwo j)
#guard answersAre (one.L 8 (arg 3)) [n 3]
#guard answersAre (oneTwo.L 8 (arg 3)) [n 3]
/- Two patterns deep, with one name and with two: refused, as before, and the message says what to write. -/
/--
error: logic: `Cleap.Bridge.A10Tests.two` makes the recursive call `two k`, where `k` is another name for `n`. The supported argument is `n`, and at this depth the present translation knows it only by that name: write `n` in the call.
-/
#guard_msgs in
@[logic] def two : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; .succ (two k)
/--
error: logic: `Cleap.Bridge.A10Tests.twoTwo` makes the recursive call `twoTwo j`, where `j` is another name for `n`. The supported argument is `n`, and at this depth the present translation knows it only by that name: write `n` in the call.
-/
#guard_msgs in
@[logic] def twoTwo : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; let j := k; .succ (twoTwo j)
/-- As the message says to write it. -/
@[logic] def two : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (two n)
#guard answersAre (two.L 8 (arg 5)) [n 2]
/- A name for a part that isn't supported: refused as without the name. -/
/--
error: logic: `Cleap.Bridge.A10Tests.short` makes the recursive call `short (N.succ k)` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A10Tests.short`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def short : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; .succ (short (.succ k))

end Cleap.Bridge.A10Tests
