import Cleap.Bridge.A11Tests

/-!
# Cleap.Bridge.A12Tests: the tests of step A12

doc/TASK-A12.md: a recursive call at the binder of a `fun` that is applied to a variable where it stands is
translated as the call at the variable. The lifter and the reader of the source term share `resolveCalls`, so
each program is compared with one written out by hand (L6): its code, its results and its term.

* **L3.** What Lean leaves of `n |> fun k => b`.
* **T1.** `piped`: graph, keys, results and the runs of a choice are those of the program with `n`.
* **T2.** Shadowing, a binder between, `let` and `fun` inside each other, two binders.
* **T3.** Another use of the name stays as written.
* **T4.** A `fun` applied to anything else: refused, with the words there were.
* **T5.** An index shifted wrongly is noticed.
-/

open Cleap Cleap.Std Cleap.Tests
open Cleap.Source (Val)
open Cleap.Bridge.Graph (numGraph)
open Cleap.Bridge.A11Tests (arg num)

set_option linter.unusedVariables false

namespace Cleap.Bridge.A12Tests

@[logic] def coin : N := .zero <|> .succ .zero

/-! ## L3: the shape -/

/-- Whether a term is `(fun k => b) x`, with a variable `x` of the declaration, and nothing around it. -/
def isApplied : Lean.Expr → Bool
  | .lam _ _ (.app (.lam ..) (.bvar 0)) _ => true
  | _ => false
def g (n : N) : N := n
def shape1 (n : N) : N := n |> fun k => g k
def shape2 (n : N) : N := n |> (g ·)
def shape3 (n : N) : N := (fun k => g k) n
def shape4 (n : N) : N := (fun k => g k) <| n
/-- With a function's name there is no `fun` left, so nothing to resolve. -/
def shape5 (n : N) : N := n |> g
open Lean in
run_meta do
  for (f, applied) in [(``shape1, true), (``shape2, true), (``shape3, true), (``shape4, true), (``shape5, false)] do
    let .defnInfo d ← getConstInfo f | throwError "`{f}` isn't a definition"
    unless isApplied d.value == applied do throwError "`{f}` has another shape:{indentExpr d.value}"

/-! ## T1: the call at the variable -/

@[logic] def piped : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => n |> fun k => .succ (piped k)
/-- With `n` written. -/
@[logic] def direct : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (direct n)
#guard answersAre (piped.L 8 (arg 5)) [num 2]
#guard answersAre (direct.L 8 (arg 5)) [num 2]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code piped direct

@[logic] def pipedQ : N := let x : N := free; piped x
@[logic] def directQ : N := let x : N := free; direct x
#guard_msgs (drop info) in
#logic_pairing pipedQ
#guard_msgs (drop info) in
#logic_pairing directQ
#guard_msgs (drop info) in
#logic_graph pipedQ public x
#guard_msgs (drop info) in
#logic_graph directQ public x
/-- **The graphs are the same.** -/
example (n : Nat) (v : Val .nat) : numGraph pipedQ.body n v ↔ numGraph directQ.body n v := Iff.rfl
#guard_msgs (drop info) in
#logic_graph_sound pipedQ
#guard_msgs (drop info) in
#logic_graph_covers pipedQ

/-- One pattern deep, where the call was accepted already. -/
@[logic] def one : N → N
  | .zero => .zero | .succ n => n |> fun k => .succ (one k)
@[logic] def oneQ : N := let x : N := free; one x
#guard_msgs (drop info) in
#logic_pairing oneQ
/--
info: #logic_graph Cleap.Bridge.A12Tests.oneQ: public input x : N; private bindings: none
observation: the result, of type N
oneQ.graph: the graph, relating each public input to the results it admits
oneQ.graph_iff: at the input x, the result v is in the graph exactly when v = Val.ofNat (x + 0)
-/
#guard_msgs in
#logic_graph oneQ public x

/-- Inside an argument: refused until now (it was a test of step A11). -/
@[logic] def inArg : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (n |> fun k => .succ (inArg k))
@[logic] def inArgN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (.succ (inArgN n))
#guard answersAre (inArg.L 12 (arg 6)) [num 9]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code inArg inArgN

/-- A choice in the argument that isn't structural: one run for each call. -/
@[logic] def acc : N → N → N
  | .zero, a => a | .succ .zero, a => a | .succ (.succ n), a => n |> fun k => acc k (add coin (add a a))
@[logic] def accN : N → N → N
  | .zero, a => a | .succ .zero, a => a | .succ (.succ n), a => accN n (add coin (add a a))
#guard answersAre (acc.L 12 .root (arg 4) (arg 0)) [num 0, num 1, num 2, num 3]
#guard answersAre (accN.L 12 .root (arg 4) (arg 0)) [num 0, num 1, num 2, num 3]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code acc accN

/-- A choice that the same `fun` binds, used twice: it is run once (L5). -/
@[logic] def shared : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => (fun c k => add c (add c (shared k))) coin n
@[logic] def sharedN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let c := coin; add c (add c (sharedN n))
/-- Two choices. -/
@[logic] def apart : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => n |> fun k => add coin (add coin (apart k))
#guard answersAre (shared.L 12 .root (arg 2)) [num 0, num 2]
#guard answersAre (sharedN.L 12 .root (arg 2)) [num 0, num 2]
#guard answersAre (apart.L 12 .root (arg 2)) [num 0, num 1, num 1, num 2]

/-! ## T2 and T3: which binder a name is

Each program ends in `N` for the one written out by hand: the same term, but for the variable in the call. -/

/-- The inner binder has the outer one's name, and the call is at the inner one. -/
@[logic] def inner : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => a |> fun k => add k (n |> fun k => .succ (inner k a))
@[logic] def innerN : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => a |> fun k => add k (n |> fun k => .succ (innerN n a))
/-- The call is at the outer one, beside an inner one. -/
@[logic] def outer : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => n |> fun k => add (a |> fun k => k) (outer k a)
@[logic] def outerN : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => n |> fun k => add (a |> fun k => k) (outerN n a)
/-- Binders between the `fun` and the call: of a `fun` applied to another variable, of one applied to a
choice, of a `let`, and of a function value. -/
@[logic] def between : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => n |> fun k => a |> fun z => coin |> fun c => let d := coin;
      let f := fun (y : N) => add c (add d (between k y)); f z
@[logic] def betweenN : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => n |> fun k => a |> fun z => coin |> fun c => let d := coin;
      let f := fun (y : N) => add c (add d (betweenN n y)); f z
/-- `let` inside `fun`: the `let` goes, as in step A11. -/
@[logic] def letIn : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (n |> fun k => let j := k; .succ (letIn j))
@[logic] def letInN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (n |> fun k => .succ (letInN n))
/-- `fun` inside `let`: the `let` stays, since the `fun` is applied to its name. -/
@[logic] def inLet : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (let k := n; k |> fun j => .succ (inLet j))
@[logic] def inLetN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add n (let k := n; k |> fun j => .succ (inLetN n))
/-- Two binders, the second one structural. -/
@[logic] def second : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => (fun b k => .succ (second k b)) a n
@[logic] def secondN : N → N → N
  | .zero, a => a | .succ .zero, a => a
  | .succ (.succ n), a => (fun b k => .succ (secondN n b)) a n
/-- The same, where the second argument is itself a name, and the first one a choice. -/
@[logic] def secondName : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => n |> fun k => (fun c j => add c (secondName j)) coin k
@[logic] def secondNameN : N → N
  | .zero => .zero | .succ .zero => .zero
  | .succ (.succ n) => n |> fun k => (fun c j => add c (secondNameN n)) coin k
/-- T3: a use that isn't structural stays as written. -/
@[logic] def both : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => n |> fun k => add k (both k)
@[logic] def bothN : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => n |> fun k => add k (bothN n)

#guard answersAre (inner.L 12 (arg 4) (arg 1)) [num 5]
#guard answersAre (outer.L 12 (arg 4) (arg 1)) [num 3]
#guard answersAre (between.L 12 .root (arg 2) (arg 1)) [num 1, num 2, num 2, num 3]
#guard answersAre (letIn.L 12 (arg 6)) [num 9]
#guard answersAre (inLet.L 12 (arg 6)) [num 9]
#guard answersAre (second.L 12 (arg 5) (arg 1)) [num 3]
#guard answersAre (secondName.L 12 .root (arg 4)) [num 0, num 1, num 1, num 2]
#guard answersAre (both.L 12 (arg 6)) [num 6]
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code inner innerN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code outer outerN
/--
info: the same code: 4 definitions
-/
#guard_msgs in
#same_code between betweenN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code letIn letInN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code inLet inLetN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code second secondN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code secondName secondNameN
/--
info: the same code: 6 definitions
-/
#guard_msgs in
#same_code both bothN

/-! ## T5: a wrong shift -/

/-- The skeleton of a definition of this file: what both readers read. -/
def skeleton (f : Lean.Name) : Lean.Name := `LogicSkel.Cleap.Bridge.A12Tests ++ f

/-- The value of a structural recursion, and the place of its structural argument. -/
def valueOf (f : Lean.Name) : Lean.MetaM (Lean.Expr × Nat) := do
  let some i := Lean.Elab.Structural.eqnInfoExt.find? (← Lean.getEnv) f
    | throwError "`{f}` isn't a structural recursion"
  return (i.value, i.recArgPos)

/-- The programs whose calls, resolved with `under`, aren't those of the program written out by hand. The
comparison is of the whole terms, where every variable is bound, up to the names of binders. -/
def wrongWith (under : Nat → Lean.Expr → Lean.Expr) : Lean.MetaM (List String) :=
  ["inner", "outer", "between", "letIn", "inLet", "second", "secondName", "both"].filterMapM fun s => do
    let f := skeleton (.mkSimple s)
    let g := skeleton (.mkSimple (s ++ "N"))
    let (v, k) ← valueOf f
    let (w, _) ← valueOf g
    let r := Cleap.Meta.resolveCallsWith under (if · == f then some k else none) v
    -- The function's own name, and those of its matchers.
    let r := r.replace fun | .const c ls => some (.const (c.replacePrefix f g) ls) | _ => none
    return if r == w then none else some s

/-- What a test of the shift has to see: none wrong with the real one, and which with a wrong one. -/
def sees (under : Nat → Lean.Expr → Lean.Expr) (expected : List String) : Lean.MetaM Unit := do
  let found ← wrongWith under
  unless found == expected do throwError "wrong: {found}"

run_meta
  sees Cleap.Meta.underBinders []
  -- No shift; one too few; one too many.
  let all := ["inner", "outer", "between", "letIn", "inLet", "second", "secondName", "both"]
  sees (fun _ e => e) all
  sees (fun k => Cleap.Meta.underBinders (k - 1)) all
  sees (fun k => Cleap.Meta.underBinders (k + 1)) all
  -- One index wrong: under one binder, and under the five down to the call in `between`.
  sees (fun k => Cleap.Meta.underBinders (if k == 1 then 0 else k)) (all.erase "between")
  sees (fun k => Cleap.Meta.underBinders (if k == 5 then 4 else k)) ["between"]

/-! ## T4: what stays refused -/

/--
info: fail to show termination for
  Cleap.Bridge.A12Tests.atCoin
with errors
failed to infer structural recursion:
Cannot use parameter #1:
  failed to eliminate recursive application
    atCoin coin


failed to prove termination, possible solutions:
n k : N
⊢ sizeOf k < 1 + (1 + sizeOf n)
-/
#guard_msgs in
#message @[logic] def atCoin : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => (coin) |> fun k => atCoin k
/--
info: fail to show termination for
  Cleap.Bridge.A12Tests.atId.G
with errors
failed to infer structural recursion:
Not considering parameter #1 of Cleap.Bridge.A12Tests.atId.G:
  it is unchanged in the recursive calls
Not considering parameter #2 of Cleap.Bridge.A12Tests.atId.G:
  it is unchanged in the recursive calls
Cannot use parameter #3:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) k
Cannot use parameter #4:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) k


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
                x1 x2
-/
#guard_msgs in
#message @[logic] def atId : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => (id n) |> fun k => atId k
/--
info: logic: `Cleap.Bridge.A12Tests.atSucc` makes the recursive call `atSucc k` in the alternative `succ (succ n)`, where the supported argument is `n`. Lean accepts the recursion of `Cleap.Bridge.A12Tests.atSucc`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
#message @[logic] def atSucc : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => (n.succ) |> fun k => atSucc k
/- A `fun` that gives its argument back is a computation too (L2). -/
/--
info: fail to show termination for
  Cleap.Bridge.A12Tests.atFun.G
with errors
failed to infer structural recursion:
Not considering parameter #1 of Cleap.Bridge.A12Tests.atFun.G:
  it is unchanged in the recursive calls
Not considering parameter #2 of Cleap.Bridge.A12Tests.atFun.G:
  it is unchanged in the recursive calls
Cannot use parameter #3:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) k_1
Cannot use parameter #4:
  failed to eliminate recursive application
    G k✝ lvl✝ (Supply.site 0 s✝) k_1


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
                 x1 x2
-/
#guard_msgs in
#message @[logic] def atFun : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => n |> (fun k => k) |> fun k => atFun k
/- A `fun` passed as an argument: nothing says what it is applied to (L2). -/
def app (f : N → N) (x : N) : N := f x
/--
info: fail to show termination for
  Cleap.Bridge.A12Tests.passed
with errors
failed to infer structural recursion:
Cannot use parameter #1:
  failed to eliminate recursive application
    passed k


failed to prove termination, possible solutions:
n k : N
⊢ sizeOf k < 1 + (1 + sizeOf n)
-/
#guard_msgs in
#message @[logic] def passed : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => app (fun k => passed k) n
/- A `fun` that a `let` names isn't applied where it stands. -/
/--
info: fail to show termination for
  Cleap.Bridge.A12Tests.named
with errors
failed to infer structural recursion:
Cannot use parameter #1:
  failed to eliminate recursive application
    named k


failed to prove termination, possible solutions:
n k : N
⊢ sizeOf k < 1 + (1 + sizeOf n)
-/
#guard_msgs in
#message @[logic] def named : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => let f := fun (k : N) => named k; f n
/- The name stands beside a call at a computed value, which is the reason. -/
/--
info: logic: `Cleap.Bridge.A12Tests.beside` makes the recursive call `beside (id n)`, and its argument is computed: it isn't a part that the pattern takes off. Lean accepts the recursion of `Cleap.Bridge.A12Tests.beside`; the present translation has no justification for a call of this shape.
-/
#guard_msgs in
#message @[logic] def beside : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add (n |> fun k => beside k) (beside (id n))
/-- A refusal leaves nothing: the name is free. -/
@[logic] def beside : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => add (n |> fun k => beside k) (beside n)
#guard answersAre (beside.L 8 (arg 4)) [num 0]

end Cleap.Bridge.A12Tests
