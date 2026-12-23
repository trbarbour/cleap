import Cleap.Bridge.A8Tests

/-!
# Cleap.Bridge.A11Tests: the tests of step A11

doc/TASK-A11.md: a recursive call at a name that a `let` gives to the innermost variable of the pattern, two
patterns deep and more, is translated as the call at the variable.

* **T1.** `two`, `twoTwo`: the answers, the generated code and the graph are those of the program with `n`.
* **T2.** The name used elsewhere too; a name for something that isn't a variable: refused, with its reason.
* **T3.** Beside it, the name of a choice is still one choice.
* **T4.** A `mutual` block; a list, three patterns deep, a name read by a match, a call for another part.
* What stays refused for another reason is refused for that reason.
-/

open Cleap Cleap.Std Cleap.Tests
open Cleap.Source (Val)
open Cleap.Bridge.Graph (numGraph)

set_option linter.unusedVariables false

namespace Cleap.Bridge.A11Tests

/-- A number as an argument of a lifted function. -/
def arg : Nat → N.L
  | 0 => .zero
  | k + 1 => .succ (arg k)

/-- A number as an answer. -/
def num : Nat → N
  | 0 => .zero
  | k + 1 => .succ (num k)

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

/-- **The generated code of `f` is that of `g`** (L3): the same declarations, equal but for the names of
bound variables and the function's own name. Reports how many there are. -/
elab "#same_code " f:ident g:ident : command => Lean.Elab.Command.liftTermElabM do
  let env ← Lean.getEnv
  let ns := `Cleap.Bridge.A11Tests
  let (f, g) := (ns ++ f.getId, ns ++ g.getId)
  let generated := fun (x : Lean.Name) => (Cleap.Meta.generatedExt.getState env).foldl (init := #[])
    fun (ds : Array Lean.Name) d => if x.isPrefixOf d then ds.push d else ds
  let own := fun (n : Lean.Name) => (n.replacePrefix f `self).replacePrefix g `self
  let shape := fun (e : Lean.Expr) => e.replace fun
    | .const n ls => some (.const (own n) ls)
    | _ => none
  let ds := generated f
  let missing := (generated g).filter fun d => !(ds.map own).contains (own d)
  unless missing.isEmpty && ds.size == (generated g).size do throwError "not the same declarations: {missing}"
  let mut n : Nat := 0
  for d in ds do
    let some a := env.find? d | continue
    let some b := env.find? (d.replacePrefix f g) | throwError "`{d}` has no counterpart"
    unless shape a.type == shape b.type do throwError "the types of `{d}` differ"
    if let (some v, some w) := (a.value?, b.value?) then
      unless shape v == shape w do throwError "the values of `{d}` differ"
      n := n + 1
  if n == 0 then throwError "nothing to compare"
  Lean.logInfo m!"the same code: {n} definitions"

/-! ## T1: the programs refused until now -/

@[logic] def two : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; .succ (two k)
@[logic] def twoTwo : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; let j := k; .succ (twoTwo j)
/-- With `n` written. -/
@[logic] def direct : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (direct n)
#guard answersAre (two.L 8 (arg 5)) [num 2]
#guard answersAre (twoTwo.L 8 (arg 5)) [num 2]
#guard answersAre (direct.L 8 (arg 5)) [num 2]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code two direct
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code twoTwo direct

@[logic] def twoQ : N := let x : N := free; two x
@[logic] def twoTwoQ : N := let x : N := free; twoTwo x
@[logic] def directQ : N := let x : N := free; direct x
#guard_msgs (drop info) in
#logic_pairing twoQ
#guard_msgs (drop info) in
#logic_pairing twoTwoQ
#guard_msgs (drop info) in
#logic_pairing directQ
/--
info: #logic_graph Cleap.Bridge.A11Tests.twoQ: public input x : N; private bindings: none
observation: the result, of type N
twoQ.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.A11Tests.twoQ.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a recursion other than addition (`recNat` whose step is not the successor of the recursive result)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph twoQ public x
#guard_msgs (drop info) in
#logic_graph twoTwoQ public x
#guard_msgs (drop info) in
#logic_graph directQ public x
/-- **The graphs are the same.** -/
example (n : Nat) (v : Val .nat) : numGraph twoQ.body n v ↔ numGraph directQ.body n v := Iff.rfl
example (n : Nat) (v : Val .nat) : numGraph twoTwoQ.body n v ↔ numGraph directQ.body n v := Iff.rfl

#guard_msgs (drop info) in
#logic_graph_sound twoQ
#guard_msgs (drop info) in
#logic_graph_covers twoQ

/-- One pattern deep, where the call was accepted already. -/
@[logic] def one : N → N
  | .zero => .zero | .succ n => let k := n; .succ (one k)
@[logic] def oneQ : N := let x : N := free; one x
#guard_msgs (drop info) in
#logic_pairing oneQ
/--
info: #logic_graph Cleap.Bridge.A11Tests.oneQ: public input x : N; private bindings: none
observation: the result, of type N
oneQ.graph: the graph, relating each public input to the results it admits
oneQ.graph_iff: at the input x, the result v is in the graph exactly when v = Val.ofNat (x + 0)
-/
#guard_msgs in
#logic_graph oneQ public x

/-! ## T2: the name used elsewhere, and names for other things -/

/-- The name in the call and in the result: the `let` stays, and the call is at `n`. -/
@[logic] def both : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; add k (both k)
@[logic] def bothN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; add k (bothN n)
#guard answersAre (both.L 12 (arg 6)) [num 6]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code both bothN

/- The pattern's own value again: Lean's error. -/
/--
info: fail to show termination for
  Cleap.Bridge.A11Tests.again
with errors
failed to infer structural recursion:
Cannot use parameter #1:
  failed to eliminate recursive application
    again k


failed to prove termination, possible solutions:
n : N
k : N := n.succ.succ
⊢ False
-/
#guard_msgs in
#message @[logic] def again : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := N.succ (.succ n); again k
/- One constructor put back: refused as without the name. -/
/--
error: logic: `Cleap.Bridge.A11Tests.back` makes the recursive call `back k` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A11Tests.back`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def back : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := N.succ n; back k
/- The value of a function: refused in the words there were. -/
/--
info: fail to show termination for
  Cleap.Bridge.A11Tests.viaId.G
with errors
failed to infer structural recursion:
Not considering parameter #1 of Cleap.Bridge.A11Tests.viaId.G:
  it is unchanged in the recursive calls
Not considering parameter #2 of Cleap.Bridge.A11Tests.viaId.G:
  it is unchanged in the recursive calls
Cannot use parameter #3:
  failed to eliminate recursive application
    G k✝ lvl✝ k


failed to prove termination, possible solutions:
lvl✝ : Nat
n_2 n_3 : Std.N.L
k : Std.N.L := KicsLean.rigid1 id lvl✝ n_3
⊢ sizeOf (KicsLean.rigid1 id lvl✝ n_3) < 1 + sizeOf n_2
-/
#guard_msgs in
#message @[logic] def viaId : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := id n; .succ (viaId k)

/-! ## T3: sharing -/

@[logic] def coin : N := .zero <|> .succ .zero
/-- One choice, used twice, beside the name of a variable. -/
@[logic] def shared : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => let c := coin; let k := n; add c (add c (shared k))
@[logic] def sharedN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let c := coin; add c (add c (sharedN n))
/-- Two choices. -/
@[logic] def apart : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => let k := n; add coin (add coin (apart k))
#guard answersAre (shared.L 12 .root (arg 2)) [num 0, num 2]
#guard answersAre (apart.L 12 .root (arg 2)) [num 0, num 1, num 1, num 2]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code shared sharedN

/-! ## T4: other places -/

mutual
/-- Through another member. -/
@[logic] def ev : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; .succ (od k)
@[logic] def od : N → N
  | .zero => .zero | .succ n => ev n
end
#guard answersAre (ev.L 8 (arg 5)) [num 2]
mutual
@[logic] def evN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (odN n)
@[logic] def odN : N → N
  | .zero => .zero | .succ n => evN n
end
#guard answersAre (evN.L 8 (arg 5)) [num 2]

/-- A list. -/
@[logic] def pairs : List N → N
  | [] => .zero | [x] => x | x :: y :: r => let t := r; add y (pairs t)
#guard answersAre (pairs.L 8 (.cons (arg 5) (.cons (arg 1) (.cons (arg 2) .nil)))) [num 3]
/-- Three patterns deep. -/
@[logic] def three : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ .zero) => .zero
  | .succ (.succ (.succ n)) => let k := n; .succ (three k)
#guard answersAre (three.L 8 (arg 7)) [num 2]
/-- A call that a match reads, and one in a function value. -/
@[logic] def read : N → N
  | .zero => .zero | .succ .zero => .succ .zero
  | .succ (.succ n) => let k := n; match read k with | .zero => .succ .zero | .succ m => m
#guard answersAre (read.L 8 (arg 3)) [num 0]
@[logic] def inFun : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => let k := n; let f := fun (x : N) => .succ (inFun k); f x0
where x0 : N := .zero

/-- Two recursive fields. -/
inductive Tree where
  | leaf
  | node (l : Tree) (r : Tree)
  deriving Lifted
/-- A call for the inner part and one for the outer, which the caller makes: each by a name. -/
@[logic] def nodes : Tree → N
  | .leaf => .zero | .node .leaf r => .succ (nodes r)
  | .node (.node a b) r => let q := r; let p := a; .succ (add (nodes p) (add (nodes b) (nodes q)))
#guard answersAre (nodes.L 12 (.node (.node .leaf .leaf) (.node .leaf .leaf))) [num 2]

/-! ## What stays refused -/

/- A name that a function gives to its argument isn't a `let` (L1). -/
/--
error: logic: `Cleap.Bridge.A11Tests.piped` makes the recursive call `piped k`, where `k` is another name for `n`. The supported argument is `n`, and at this depth the present translation knows it only by that name: write `n` in the call.
-/
#guard_msgs in
@[logic] def piped : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (n |> fun k => .succ (piped k))
/- Another call is at a computed value: that is the reason, and not the name beside it. -/
/--
error: logic: `Cleap.Bridge.A11Tests.beside` makes the recursive call `beside (id n)`, and its argument is computed: it isn't a part that the pattern takes off. Lean accepts the recursion of `Cleap.Bridge.A11Tests.beside`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def beside : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; add (beside k) (beside (id n))
/--
error: logic: `Cleap.Bridge.A11Tests.besideLet` makes the recursive call `besideLet j`, and its argument is computed: it isn't a part that the pattern takes off. Lean accepts the recursion of `Cleap.Bridge.A11Tests.besideLet`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
@[logic] def besideLet : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => let j := id n; let k := n; add (besideLet k) (besideLet j)
/- The name stands beside a match inside the branch, whose part is the reason. -/
/--
error: logic: `Cleap.Bridge.A11Tests.besideMatch` makes the recursive call `besideMatch p`, and `p` is taken off `n` by a match inside the alternative `succ (succ n)`. The generated level for that alternative doesn't have `p`. Lean accepts the recursion of `Cleap.Bridge.A11Tests.besideMatch`; the present translation has no justification for a call of this shape. The match stands in an argument of `add`, so it may never read `n`; a pattern that takes `n` apart would always read it.
-/
#guard_msgs in
@[logic] def besideMatch : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => let k := n; add (besideMatch k) (match n with | .zero => .zero | .succ p => besideMatch p)
/-- A refusal leaves nothing: the name is free. -/
@[logic] def beside : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let k := n; add (beside k) (beside n)
#guard answersAre (beside.L 8 (arg 4)) [num 0]

end Cleap.Bridge.A11Tests
