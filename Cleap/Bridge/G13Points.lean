import Cleap.Bridge.GraphDecide

/-!
# Cleap.Bridge.G13Points: a point decided by the fields that fix its unknowns (step G13.2)

Tests of doc/TASK-G13.md: Y4 to Y7, H2, T2, T4. Every reply is the emitted theorem's, checked by the
kernel; a member shows its unknowns, an excluded point what fails.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

set_option guard_msgs.diff false
set_option linter.unusedVariables false

namespace Cleap.Bridge.G13Points

/-! ## Two fields that read one unknown -/

@[logic] def same : N × N :=
  let y : N := free; (y, y)

#guard_msgs (drop info) in
#logic_pair_source same
#guard_msgs (drop info) in
#logic_graph same

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.same: Cleap.Bridge.G13Points.same.at44: the result is in the graph, with y = 4 (from the first field)
-/
#guard_msgs in
#logic_graph_decide same [] (.pair (.ofNat 4) (.ofNat 4)) as at44

-- Unequal fields (Y5): the second asks for another number.
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.same: Cleap.Bridge.G13Points.same.at45: the result is not in the graph: the second field is 5, and the query gives 4 there at y = 4 (from the first field)
-/
#guard_msgs in
#logic_graph_decide same [] (.pair (.ofNat 4) (.ofNat 5)) as at45

example : ¬ Cleap.Bridge.Graph.selGraph same.sel same.body () (.pair (.ofNat 4) (.ofNat 5)) := same.at45

-- A result with an undefined part is none (every result is total).
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.same: Cleap.Bridge.G13Points.same.atBot: the result is not in the graph: the first field is not a number
-/
#guard_msgs in
#logic_graph_decide same [] (.pair .bot (.ofNat 5)) as atBot
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.same: Cleap.Bridge.G13Points.same.atBot2: the result is not in the graph: the first field is not a number
-/
#guard_msgs in
#logic_graph_decide same [] .bot as atBot2

/-! ## A field that reads a successor: `(y, y + 2)` and `(y + 2, y)` -/

@[logic] def upR : N × N :=
  let y : N := free; let z : N := N.succ (N.succ y); (y, z)

@[logic] def upL : N × N :=
  let y : N := free; let z : N := N.succ (N.succ y); (z, y)

#guard_msgs (drop info) in
#logic_pair_source upR
#guard_msgs (drop info) in
#logic_graph upR
#guard_msgs (drop info) in
#logic_pair_source upL
#guard_msgs (drop info) in
#logic_graph upL

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.upR: Cleap.Bridge.G13Points.upR.at35: the result is in the graph, with y = 3 (from the first field)
-/
#guard_msgs in
#logic_graph_decide upR [] (.pair (.ofNat 3) (.ofNat 5)) as at35
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.upR: Cleap.Bridge.G13Points.upR.at34: the result is not in the graph: the second field is 4, and the query gives 5 there at y = 3 (from the first field)
-/
#guard_msgs in
#logic_graph_decide upR [] (.pair (.ofNat 3) (.ofNat 4)) as at34
-- The first field reads `y + 2`, so it fixes `y` at 1.
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.upL: Cleap.Bridge.G13Points.upL.at31: the result is in the graph, with y = 1 (from the first field)
-/
#guard_msgs in
#logic_graph_decide upL [] (.pair (.ofNat 3) (.ofNat 1)) as at31
-- H2's second case beside a field that fixes `y`: 1 is below 2.
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.upL: Cleap.Bridge.G13Points.upL.at10: the result is not in the graph: the first field is 1, and the query gives 2 there at y = 0 (from the second field)
-/
#guard_msgs in
#logic_graph_decide upL [] (.pair (.ofNat 1) (.ofNat 0)) as at10

/-! ## H2 alone: the only reading of the unknown is below its `k` -/

/-- Results from 2 on. -/
@[logic] def from2 : N :=
  let y : N := free; let z : N := failed; (atom!(y ≤ 3) &> z) <|> N.succ (N.succ y)

#guard_msgs (drop info) in
#logic_graph from2

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.from2: Cleap.Bridge.G13Points.from2.at1: the result is not in the graph: the result is 1, and no number `y` gives it as `y + 2`
-/
#guard_msgs in
#logic_graph_decide from2 [] (.ofNat 1) as at1
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.from2: Cleap.Bridge.G13Points.from2.at2: the result is in the graph, with y = 0 (from the result)
-/
#guard_msgs in
#logic_graph_decide from2 [] (.ofNat 2) as at2

/-! ## The rest of the condition is checked at the number found -/

/-- A guard over the fields. -/
@[logic] def guarded : N × N :=
  let y : N × N := free; atom!(y.1 ≤ y.2) &> y

#guard_msgs (drop info) in
#logic_pair_source guarded
#guard_msgs (drop info) in
#logic_graph guarded

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.guarded: Cleap.Bridge.G13Points.guarded.at12: the result is in the graph, with y₁ = 1 (from the first field), y₂ = 2 (from the second field)
-/
#guard_msgs in
#logic_graph_decide guarded [] (.pair (.ofNat 1) (.ofNat 2)) as at12
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.guarded: Cleap.Bridge.G13Points.guarded.at21: the result is not in the graph: the condition `y₁ ≤ y₂` fails at y₁ = 2 (from the first field), y₂ = 1 (from the second field)
-/
#guard_msgs in
#logic_graph_decide guarded [] (.pair (.ofNat 2) (.ofNat 1)) as at21

/-- **T4**: the mutant that takes the unknowns from the fields and doesn't check the guard admits the point
that the graph excludes. The kernel refuses its proof. -/
@[logic] def guardedM : N × N :=
  let y : N × N := free; atom!(y.1 ≤ y.2) &> y

#guard_msgs (drop info) in
#logic_pair_source guardedM
#guard_msgs (drop info) in
#logic_graph guardedM

/--
error: #logic_graph_decide: the mutant that doesn't check the guards finds a member with y₁ = 2 (from the first field), y₂ = 1 (from the second field), and its proof is refused
-/
#guard_msgs in
set_option logic.graph.mutantUncheckedGuard true in
#logic_graph_decide guardedM [] (.pair (.ofNat 2) (.ofNat 1)) as at21

/-! ## Y7: an unknown that nothing fixes -/

/-- `w` is read by the guard only. -/
@[logic] def third : N × N :=
  let y : N × N := free; let w : N := free; atom!(w ≤ y.1) &> y

#guard_msgs (drop info) in
#logic_pair_source third
#guard_msgs (drop info) in
#logic_graph third

-- Refused by name, also where the fields fix the others.
/--
error: #logic_graph_decide: the private unknown `w` of `Cleap.Bridge.G13Points.third` ranges over all numbers (it is not bounded by a shared choice, and no field of the result fixes it): no finite case split decides the point
-/
#guard_msgs in
#logic_graph_decide third [] (.pair (.ofNat 1) (.ofNat 2)) as at12

/-! ## Y6: the shared choices, after the fields -/

/-- `c` is `y` or `y + 1`. -/
@[logic] def shared : N × N :=
  let y : N := free; let c : N := y <|> N.succ y; (c, y)

#guard_msgs (drop info) in
#logic_pair_source shared
#guard_msgs (drop info) in
#logic_graph shared

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.shared: Cleap.Bridge.G13Points.shared.at43: the result is in the graph, with y = 3 (from the second field), c = 4 (from the first field)
-/
#guard_msgs in
#logic_graph_decide shared [] (.pair (.ofNat 4) (.ofNat 3)) as at43
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.shared: Cleap.Bridge.G13Points.shared.at53: the result is not in the graph: 2 alternatives, and each fails:
  the alternative `c = y` of the shared choice `c` fails at c = 5 (from the first field), y = 3 (from the second field)
  the alternative `c = y + 1` of the shared choice `c` fails at c = 5 (from the first field), y = 3 (from the second field)
-/
#guard_msgs in
#logic_graph_decide shared [] (.pair (.ofNat 5) (.ofNat 3)) as at53

/-- Different alternatives of the body fix different unknowns; the other one can be any number there. -/
@[logic] def either : N :=
  let x : N := free; let y : N := free; let w : N := free
  (atom!(y ≤ x) &> y) <|> (atom!(9 ≤ w) &> N.succ w)

#guard_msgs (drop info) in
#logic_graph either public x

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.either: Cleap.Bridge.G13Points.either.at1: the result is in the graph at the input, with y = 1 (from the result), w = 0 (any number: this alternative doesn't read it)
-/
#guard_msgs in
#logic_graph_decide either [2] 1 as at1
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.either: Cleap.Bridge.G13Points.either.at10: the result is in the graph at the input, with y = 0 (any number: this alternative doesn't read it), w = 9 (from the result)
-/
#guard_msgs in
#logic_graph_decide either [2] 10 as at10
/--
info: #logic_graph_decide Cleap.Bridge.G13Points.either: Cleap.Bridge.G13Points.either.at5: the result is not in the graph at the input: 2 alternatives, and each fails:
  the condition `y ≤ 2` fails at y = 5 (from the result)
  the condition `9 ≤ w` fails at w = 4 (from the result)
-/
#guard_msgs in
#logic_graph_decide either [2] 5 as at5

/-! ### One unknown fixed by different fields under different alternatives

No query has this graph yet (the joint route reads no pair below a choice, table of G12, note 12), so the
decision is run on the proposition. -/

/-- `#solve p`: the decision of `p`, with its proof checked. -/
elab "#solve " p:term : command => Lean.Elab.Command.liftTermElabM do
  let e ← Lean.Elab.Term.elabTermEnsuringType p (Lean.mkSort .zero)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  let kernel (ty pf : Lean.Expr) : Lean.MetaM Unit := do
    let pf ← Lean.instantiateMVars pf
    Lean.Meta.check pf
    unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType pf) ty do throwError "another statement"
  match ← Cleap.Bridge.Solve.solve e with
  | .member pf us => kernel e pf; Lean.logInfo m!"holds, with {us.map fun (z, n, _) => m!"{z.eraseMacroScopes} = {n}"}"
  | .excluded pf why => kernel (Lean.mkNot e) pf; Lean.logInfo m!"fails: {why.map (·.text)}"
  | .unfixed z => Lean.logInfo m!"nothing fixes {z.eraseMacroScopes}"
  | .undecided p => Lean.logInfo m!"not decided: {p}"

/--
info: holds, with [y = 1]
-/
#guard_msgs in
#solve ∃ y : Nat, Val.pair (.ofNat 1) (.ofNat 0) = Val.pair (.ofNat y) (.ofNat 0) ∨
  Val.pair (.ofNat 1) (.ofNat 0) = Val.pair (.ofNat 0) (.ofNat y)
/--
info: holds, with [y = 7]
-/
#guard_msgs in
#solve ∃ y : Nat, Val.pair (.ofNat 0) (.ofNat 7) = Val.pair (.ofNat y) (.ofNat 0) ∨
  Val.pair (.ofNat 0) (.ofNat 7) = Val.pair (.ofNat 0) (.ofNat y)
/--
info: fails: [the second field is 7, and the query gives 0 there at y = 1 (from the first field),
 the first field is 1, and the query gives 0 there at y = 7 (from the second field)]
-/
#guard_msgs in
#solve ∃ y : Nat, Val.pair (.ofNat 1) (.ofNat 7) = Val.pair (.ofNat y) (.ofNat 0) ∨
  Val.pair (.ofNat 1) (.ofNat 7) = Val.pair (.ofNat 0) (.ofNat y)
-- An unknown that no alternative reads.
/--
info: nothing fixes w
-/
#guard_msgs in
#solve ∃ y w : Nat, Val.ofNat 1 = Val.ofNat y

/-! ## A field that always fails

The pair readers refuse such a field (table of G12, note 14), so the number route has the case: the
alternative that needs the failing binding gives nothing. -/

@[logic] def failField : N :=
  let y : N := free; let z : N := failed; (atom!(y ≤ 3) &> z) <|> z

#guard_msgs (drop info) in
#logic_graph failField

/--
info: #logic_graph_decide Cleap.Bridge.G13Points.failField: Cleap.Bridge.G13Points.failField.at1: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide failField [] (.ofNat 1) as at1

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.Fixed.exists_fixed_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Fixed.exists_fixed_add
/--
info: 'Cleap.Bridge.Fixed.not_exists_fixed_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms Fixed.not_exists_fixed_add
/--
info: 'Cleap.Bridge.G13Points.shared.at53' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms shared.at53
/--
info: 'Cleap.Bridge.G13Points.either.at5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms either.at5

end Cleap.Bridge.G13Points
