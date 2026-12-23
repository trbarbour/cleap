import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele

/-!
# Cleap.Bridge.G15Numbers: an atom over numbers, with no field of a pair (step G15.2)

Tests of doc/TASK-G15.md: Y5 to Y7; T7. The operands are read as numbers: constants, inputs and unknowns by one
reader. An atom over constants only is evaluated, whichever way it comes out. A pair beside the guard changes
nothing.
-/

open Cleap.Std (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.G15Numbers

/-! ## T7: constants only. The notation `atom!(1 ≤ 2)` names no operand, so the type of its numbers is given -/

@[logic] def holds : N × N := Logic.atom (α := N) .le (.nil (Int.negSucc 0)) &> (N.zero, N.succ N.zero)

@[logic] def fails : N × N := Logic.atom (α := N) .le (.nil (Int.ofNat 1)) &> (N.zero, N.succ N.zero)

/-- The same two through numerals that the query binds: `1 ≤ 2` and `2 ≤ 1`. -/
@[logic] def holdsLet : N × N :=
  let a : N := N.succ N.zero; let b : N := N.succ a; atom!(a ≤ b) &> (a, b)

@[logic] def failsLet : N × N :=
  let a : N := N.succ N.zero; let b : N := N.succ a; atom!(b ≤ a) &> (a, b)

/--
info: holds.sourceA: the answers of `Cleap.Bridge.G15Numbers.holds` are exactly the observations of its source term (joint reading), registered as `source`:
  atom!(0 ≤ 1) &> (0, 1)
-/
#guard_msgs in
#logic_pair_source holds

/--
info: #logic_graph Cleap.Bridge.G15Numbers.holds: no public input; private bindings: none
observation: the result, of type N × N
holds.graph: the graph, the results the query admits
holds.graph_iff: the result v is in the graph exactly when 0 ≤ 1 ∧ v = Source.Val.pair (Source.Val.ofNat 0) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph holds

/--
info: #logic_graph_sound Cleap.Bridge.G15Numbers.holds:
  holds.soundAt: every result the search represents is in the graph; it holds at every schedule
  holds.soundAtRead: the same, read through holds.graph_iff
  holds.soundOfGraph: the closed soundness, by hiding the input
-/
#guard_msgs in
#logic_graph_sound holds

/--
info: #logic_graph_covers Cleap.Bridge.G15Numbers.holds at `Cleap.Bridge.defaultSchedule`:
  holds.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  holds.coversAtRead: the same, read through holds.graph_iff
  holds.coveredOfGraph: the closed coverage, by hiding the input
-/
#guard_msgs in
#logic_graph_covers holds

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.holds (from its source theorem holds.sourceA):
  certified: holds.certified
  sound: holds.sound
  covered: holds.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: holds.correct
-/
#guard_msgs in
#logic_derive_claims holds

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.holds: Cleap.Bridge.G15Numbers.holds.member: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide holds [] (.pair (.ofNat 0) (.ofNat 1)) as member

/--
info: fails.sourceA: the answers of `Cleap.Bridge.G15Numbers.fails` are exactly the observations of its source term (joint reading), registered as `source`:
  atom!(1 ≤ 0) &> (0, 1)
-/
#guard_msgs in
#logic_pair_source fails

/--
info: #logic_graph Cleap.Bridge.G15Numbers.fails: no public input; private bindings: none
observation: the result, of type N × N
fails.graph: the graph, the results the query admits
fails.graph_iff: the result v is in the graph exactly when 1 ≤ 0 ∧ v = Source.Val.pair (Source.Val.ofNat 0) (Source.Val.ofNat 1)
-/
#guard_msgs in
#logic_graph fails

/--
info: #logic_graph_sound Cleap.Bridge.G15Numbers.fails:
  fails.soundAt: every result the search represents is in the graph; it holds at every schedule
  fails.soundAtRead: the same, read through fails.graph_iff
  fails.soundOfGraph: the closed soundness, by hiding the input
-/
#guard_msgs in
#logic_graph_sound fails

/--
info: #logic_graph_covers Cleap.Bridge.G15Numbers.fails at `Cleap.Bridge.defaultSchedule`:
  fails.coversAt: every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  fails.coversAtRead: the same, read through fails.graph_iff
  fails.coveredOfGraph: the closed coverage, by hiding the input
-/
#guard_msgs in
#logic_graph_covers fails

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.fails (from its source theorem fails.sourceA):
  certified: fails.certified
  sound: fails.sound
  covered: fails.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: fails.correct
-/
#guard_msgs in
#logic_derive_claims fails

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.fails: Cleap.Bridge.G15Numbers.fails.excluded: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide fails [] (.pair (.ofNat 0) (.ofNat 1)) as excluded

/--
info: holdsLet.sourceA: the answers of `Cleap.Bridge.G15Numbers.holdsLet` are exactly the observations of its source term (joint reading), registered as `source`:
  let a := 1; let b := a + 1; atom!(a ≤ b) &> (a, b)
-/
#guard_msgs in
#logic_pair_source holdsLet

/--
info: #logic_graph Cleap.Bridge.G15Numbers.holdsLet: no public input; private bindings: deterministic a, b
observation: the result, of type N × N
holdsLet.graph: the graph, the results the query admits
holdsLet.graph_iff: the result v is in the graph exactly when 1 ≤ 2 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 2)
-/
#guard_msgs in
#logic_graph holdsLet

#guard_msgs (drop info) in
#logic_derive_claims holdsLet
/--
info: failsLet.sourceA: the answers of `Cleap.Bridge.G15Numbers.failsLet` are exactly the observations of its source term (joint reading), registered as `source`:
  let a := 1; let b := a + 1; atom!(b ≤ a) &> (a, b)
-/
#guard_msgs in
#logic_pair_source failsLet

/--
info: #logic_graph Cleap.Bridge.G15Numbers.failsLet: no public input; private bindings: deterministic a, b
observation: the result, of type N × N
failsLet.graph: the graph, the results the query admits
failsLet.graph_iff: the result v is in the graph exactly when 2 ≤ 1 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat 2)
-/
#guard_msgs in
#logic_graph failsLet

#guard_msgs (drop info) in
#logic_derive_claims failsLet
/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.holdsLet: Cleap.Bridge.G15Numbers.holdsLet.member: the result is in the graph (its condition holds, by `decide`)
-/
#guard_msgs in
#logic_graph_decide holdsLet [] (.pair (.ofNat 1) (.ofNat 2)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.failsLet: Cleap.Bridge.G15Numbers.failsLet.excluded: the result is not in the graph: its condition does not hold (by `decide`)
-/
#guard_msgs in
#logic_graph_decide failsLet [] (.pair (.ofNat 1) (.ofNat 2)) as excluded

/-- The guard that fails leaves no result, in the graph and in the source. -/
theorem fails_empty (v : Source.Val (.pair .nat .nat)) : ¬ Graph.selGraph fails.sel fails.body () v :=
  fun h => absurd ((fails.graph_iff v).mp h).1 (by decide)

/-! ## T7: a constant beside an unknown, in both orders; two unknowns; successors of an unknown; an input -/

@[logic] def beside : N × N :=
  let x : N := free; let c : N := N.succ (N.succ N.zero); atom!(x ≤ c) &> (c, x)

@[logic] def besideFirst : N × N :=
  let c : N := N.succ (N.succ N.zero); let x : N := free; atom!(c ≤ x) &> (c, x)

@[logic] def unknowns : N × N :=
  let x : N := free; let y : N := free; atom!(2 * x + 1 ≤ y + x) &> (x, y)

@[logic] def succOf : N × N :=
  let x : N := free; let y : N := N.succ x; atom!(y ≤ 2) &> (y, x)

@[logic] def input : N × N :=
  let k : N := free; let x : N := free; let c : N := N.succ N.zero; atom!(x + c ≤ k) &> (x, c)

/--
info: beside.sourceA: the answers of `Cleap.Bridge.G15Numbers.beside` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let c := 2; atom!(x ≤ c) &> (c, x)
-/
#guard_msgs in
#logic_pair_source beside

/--
info: #logic_graph Cleap.Bridge.G15Numbers.beside: no public input; private bindings: free x; deterministic c
observation: the result, of type N × N
beside.graph: the graph, the results the query admits
beside.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 2 ∧ v = Source.Val.pair (Source.Val.ofNat 2) (Source.Val.ofNat x) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph beside

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.beside (from its source theorem beside.sourceA):
  certified: beside.certified
  sound: beside.sound
  covered: beside.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: beside.correct
-/
#guard_msgs in
#logic_derive_claims beside

/--
info: besideFirst.sourceA: the answers of `Cleap.Bridge.G15Numbers.besideFirst` are exactly the observations of its source term (joint reading), registered as `source`:
  let c := 2; let x := free; atom!(c ≤ x) &> (c, x)
-/
#guard_msgs in
#logic_pair_source besideFirst

/--
info: #logic_graph Cleap.Bridge.G15Numbers.besideFirst: no public input; private bindings: free x; deterministic c
observation: the result, of type N × N
besideFirst.graph: the graph, the results the query admits
besideFirst.graph_iff: the result v is in the graph exactly when ∃ x, 2 ≤ x ∧ v = Source.Val.pair (Source.Val.ofNat 2) (Source.Val.ofNat x) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in
#logic_graph besideFirst

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.besideFirst (from its source theorem besideFirst.sourceA):
  certified: besideFirst.certified
  sound: besideFirst.sound
  covered: besideFirst.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: besideFirst.correct
-/
#guard_msgs in
#logic_derive_claims besideFirst

/--
info: unknowns.sourceA: the answers of `Cleap.Bridge.G15Numbers.unknowns` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let y := free; atom!(2 * x + 1 ≤ y + x) &> (x, y)
-/
#guard_msgs in
#logic_pair_source unknowns

/--
info: #logic_graph Cleap.Bridge.G15Numbers.unknowns: no public input; private bindings: free x, y
observation: the result, of type N × N
unknowns.graph: the graph, the results the query admits
unknowns.graph_iff: the result v is in the graph exactly when ∃ x y, 2 * x + 1 ≤ y + x ∧ v = Source.Val.pair (Source.Val.ofNat x) (Source.Val.ofNat y) (nested existentials in binding order, one per private binder: x, y; step G9.1)
-/
#guard_msgs in
#logic_graph unknowns

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.unknowns (from its source theorem unknowns.sourceA):
  certified: unknowns.certified
  sound: unknowns.sound
  covered: unknowns.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: unknowns.correct
-/
#guard_msgs in
#logic_derive_claims unknowns

/--
info: succOf.sourceA: the answers of `Cleap.Bridge.G15Numbers.succOf` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let y := x + 1; atom!(y ≤ 2) &> (y, x)
-/
#guard_msgs in
#logic_pair_source succOf

/--
info: #logic_graph Cleap.Bridge.G15Numbers.succOf: no public input; private bindings: free x; deterministic y
observation: the result, of type N × N
succOf.graph: the graph, the results the query admits
succOf.graph_iff: the result v is in the graph exactly when ∃ x, x + 1 ≤ 2 ∧ v = Source.Val.pair (Source.Val.ofNat (x + 1)) (Source.Val.ofNat x) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph succOf

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.succOf (from its source theorem succOf.sourceA):
  certified: succOf.certified
  sound: succOf.sound
  covered: succOf.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: succOf.correct
-/
#guard_msgs in
#logic_derive_claims succOf

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.beside: Cleap.Bridge.G15Numbers.beside.member: the result is in the graph, with x = 1 (from the second field)
-/
#guard_msgs in
#logic_graph_decide beside [] (.pair (.ofNat 2) (.ofNat 1)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.beside: Cleap.Bridge.G15Numbers.beside.excluded: the result is not in the graph: the condition `x ≤ 2` fails at x = 3 (from the second field)
-/
#guard_msgs in
#logic_graph_decide beside [] (.pair (.ofNat 2) (.ofNat 3)) as excluded

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.besideFirst: Cleap.Bridge.G15Numbers.besideFirst.member: the result is in the graph, with x = 3 (from the second field)
-/
#guard_msgs in
#logic_graph_decide besideFirst [] (.pair (.ofNat 2) (.ofNat 3)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.besideFirst: Cleap.Bridge.G15Numbers.besideFirst.excluded: the result is not in the graph: the condition `2 ≤ x` fails at x = 1 (from the second field)
-/
#guard_msgs in
#logic_graph_decide besideFirst [] (.pair (.ofNat 2) (.ofNat 1)) as excluded

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.unknowns: Cleap.Bridge.G15Numbers.unknowns.member: the result is in the graph, with x = 1 (from the first field), y = 2 (from the second field)
-/
#guard_msgs in
#logic_graph_decide unknowns [] (.pair (.ofNat 1) (.ofNat 2)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.unknowns: Cleap.Bridge.G15Numbers.unknowns.excluded: the result is not in the graph: the condition `2 * x + 1 ≤ y + x` fails at x = 1 (from the first field), y = 1 (from the second field)
-/
#guard_msgs in
#logic_graph_decide unknowns [] (.pair (.ofNat 1) (.ofNat 1)) as excluded

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.succOf: Cleap.Bridge.G15Numbers.succOf.member: the result is in the graph, with x = 1 (from the first field)
-/
#guard_msgs in
#logic_graph_decide succOf [] (.pair (.ofNat 2) (.ofNat 1)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.succOf: Cleap.Bridge.G15Numbers.succOf.excluded: the result is not in the graph: the condition `x + 1 ≤ 2` fails at x = 2 (from the first field)
-/
#guard_msgs in
#logic_graph_decide succOf [] (.pair (.ofNat 3) (.ofNat 2)) as excluded

/--
info: input.sourceA: the answers of `Cleap.Bridge.G15Numbers.input` are exactly the observations of its source term (joint reading), registered as `source`:
  let k := free; let x := free; let c := 1; atom!(x + c ≤ k) &> (x, c)
-/
#guard_msgs in
#logic_pair_source input

/--
info: #logic_graph Cleap.Bridge.G15Numbers.input: public input k : N; private bindings: free x; deterministic c
observation: the result, of type N × N
input.graph: the graph, relating each public input to the results it admits
input.graph_iff: at the input k, the result v is in the graph exactly when ∃ x, x + 1 ≤ k ∧ v = Source.Val.pair (Source.Val.ofNat x) (Source.Val.ofNat 1) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph input public k

/--
info: #logic_graph_sound Cleap.Bridge.G15Numbers.input:
  input.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  input.soundAtRead: the same, read through input.graph_iff
  the closed soundness is `Cleap.Bridge.G15Numbers.input.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound input

/--
info: #logic_graph_covers Cleap.Bridge.G15Numbers.input at `Cleap.Bridge.defaultSchedule`:
  input.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  input.coversAtRead: the same, read through input.graph_iff
  the closed coverage is `Cleap.Bridge.G15Numbers.input.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers input

/-! ## T7: two binders of the same name, one hiding the other: the operand is the binder, not the name -/

@[logic] def hidden : N × N :=
  let x : N := N.succ N.zero; let y : N := x; let x : N := free; atom!(x ≤ y) &> (y, x)

/--
info: hidden.sourceA: the answers of `Cleap.Bridge.G15Numbers.hidden` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := 1; let y := x; let x_1 := free; atom!(x_1 ≤ y) &> (y, x_1)
-/
#guard_msgs in
#logic_pair_source hidden

/--
info: #logic_graph Cleap.Bridge.G15Numbers.hidden: no public input; private bindings: free x_1; deterministic x, y
observation: the result, of type N × N
hidden.graph: the graph, the results the query admits
hidden.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ v = Source.Val.pair (Source.Val.ofNat 1) (Source.Val.ofNat x) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in
#logic_graph hidden

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.hidden (from its source theorem hidden.sourceA):
  certified: hidden.certified
  sound: hidden.sound
  covered: hidden.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: hidden.correct
-/
#guard_msgs in
#logic_derive_claims hidden

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.hidden: Cleap.Bridge.G15Numbers.hidden.member: the result is in the graph, with x = 0 (from the second field)
-/
#guard_msgs in
#logic_graph_decide hidden [] (.pair (.ofNat 1) (.ofNat 0)) as member

/--
info: #logic_graph_decide Cleap.Bridge.G15Numbers.hidden: Cleap.Bridge.G15Numbers.hidden.excluded: the result is not in the graph: the condition `x ≤ 1` fails at x = 2 (from the second field)
-/
#guard_msgs in
#logic_graph_decide hidden [] (.pair (.ofNat 1) (.ofNat 2)) as excluded

/-! ## Refused by name: an operand that fails, and one bound by a choice -/

set_option linter.unusedVariables false in
@[logic] def onFailed : N × N :=
  let x : N := free; let z : N := failed; atom!(z ≤ 3) &> (x, x)

@[logic] def onChoice : N × N :=
  let z : N := N.zero <|> N.succ N.zero; atom!(z ≤ 0) &> (z, z)

/--
error: #logic_pair_source: no pair is left: the program fails before it builds a pair (`Prod.L.fail` at the root)
-/
#guard_msgs in
#logic_pair_source onFailed

/--
error: #logic_pair_source: a pair below a choice (the choice comes before the pair)
-/
#guard_msgs in
#logic_pair_source onChoice

/-! ## Y6: the same guard with and without a pair beside it, unread or opened -/

@[logic] def alone : N × N := let x : N := free; atom!(x ≤ 2) &> (x, N.zero)

set_option linter.unusedVariables false in
@[logic] def withPair : N × N :=
  let x : N := free; let p : N × N := free; atom!(x ≤ 2) &> (x, N.zero)

@[logic] def withOpened : N × N :=
  let x : N := free; let p : N × N := free; match p with | (_, _) => atom!(x ≤ 2) &> (x, N.zero)

/--
info: alone.sourceA: the answers of `Cleap.Bridge.G15Numbers.alone` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 2) &> (x, 0)
-/
#guard_msgs in
#logic_pair_source alone

/--
info: #logic_graph Cleap.Bridge.G15Numbers.alone: no public input; private bindings: free x
observation: the result, of type N × N
alone.graph: the graph, the results the query admits
alone.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 2 ∧ v = Source.Val.pair (Source.Val.ofNat x) (Source.Val.ofNat 0) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph alone

#guard_msgs (drop info) in
#logic_derive_claims alone
/--
info: withPair.sourceA: the answers of `Cleap.Bridge.G15Numbers.withPair` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let p := free; atom!(x ≤ 2) &> (x, 0)
-/
#guard_msgs in
#logic_pair_source withPair

/--
info: #logic_graph Cleap.Bridge.G15Numbers.withPair: no public input; private bindings: free x, p
observation: the result, of type N × N
withPair.graph: the graph, the results the query admits
withPair.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 2 ∧ v = Source.Val.pair (Source.Val.ofNat x) (Source.Val.ofNat 0) (nested existentials in binding order, one per private binder: x; step G9.1) (`p` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph withPair

#guard_msgs (drop info) in
#logic_derive_claims withPair
/--
info: withOpened.sourceA: the answers of `Cleap.Bridge.G15Numbers.withOpened` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let p := free; match p with | (n, n_1) => atom!(x ≤ 2) &> (x, 0)
-/
#guard_msgs in
#logic_pair_source withOpened

/--
info: #logic_graph Cleap.Bridge.G15Numbers.withOpened: no public input; private bindings: free x, p
observation: the result, of type N × N
withOpened.graph: the graph, the results the query admits
withOpened.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 2 ∧ v = Source.Val.pair (Source.Val.ofNat x) (Source.Val.ofNat 0) (nested existentials in binding order, one per private binder: x; step G9.1) (`p` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph withOpened

#guard_msgs (drop info) in
#logic_derive_claims withOpened
/-- The three graphs are one. -/
theorem same_graph (v : Source.Val (.pair .nat .nat)) :
    (Graph.selGraph alone.sel alone.body () v ↔ Graph.selGraph withPair.sel withPair.body () v) ∧
    (Graph.selGraph alone.sel alone.body () v ↔ Graph.selGraph withOpened.sel withOpened.body () v) :=
  ⟨(alone.graph_iff v).trans (withPair.graph_iff v).symm,
    (alone.graph_iff v).trans (withOpened.graph_iff v).symm⟩

/-! ## Y7: a query without a supply owes no key consistency, and the requests come in any order, each twice -/

@[logic] def graphFirst : N := N.succ N.zero
@[logic] def claimsFirst : N := N.succ N.zero

#guard_msgs (drop info) in
#logic_pairing graphFirst
#guard_msgs (drop info) in
#logic_pairing claimsFirst

/--
info: graphFirst: keys: graphFirst.L.keys; key consistency: not needed (the program takes no supply: it has no choice, unknown or atom whose identity could clash)
-/
#guard_msgs in
#logic_keys graphFirst

/--
info: #logic_graph Cleap.Bridge.G15Numbers.graphFirst: no public input; private bindings: none
observation: the result, of type N
graphFirst.graph: the graph, the results the query admits
graphFirst.graph_iff: the result v is in the graph exactly when v = Source.Val.ofNat 1
-/
#guard_msgs in
#logic_graph graphFirst

/--
error: #logic_graph: `Cleap.Bridge.G15Numbers.graphFirst.pubs` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
#logic_graph graphFirst

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.graphFirst:
  certified: graphFirst.certified
  sound: graphFirst.sound
  covered: graphFirst.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: graphFirst.correct
-/
#guard_msgs in
#logic_derive_claims graphFirst

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.graphFirst:
  certified: graphFirst.certified
  sound: graphFirst.sound
  covered: graphFirst.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: graphFirst.correct
-/
#guard_msgs in
#logic_derive_claims graphFirst

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.claimsFirst:
  certified: claimsFirst.certified
  sound: claimsFirst.sound
  covered: claimsFirst.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: claimsFirst.correct
-/
#guard_msgs in
#logic_derive_claims claimsFirst

/--
info: #logic_derive_claims Cleap.Bridge.G15Numbers.claimsFirst:
  certified: claimsFirst.certified
  sound: claimsFirst.sound
  covered: claimsFirst.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf; no key consistency is needed (the program takes no supply)
  correct: claimsFirst.correct
-/
#guard_msgs in
#logic_derive_claims claimsFirst

/--
info: #logic_graph Cleap.Bridge.G15Numbers.claimsFirst: no public input; private bindings: none
observation: the result, of type N
claimsFirst.graph: the graph, the results the query admits
claimsFirst.graph_iff: the result v is in the graph exactly when v = Source.Val.ofNat 1
-/
#guard_msgs in
#logic_graph claimsFirst

/--
error: #logic_graph: `Cleap.Bridge.G15Numbers.claimsFirst.pubs` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
#logic_graph claimsFirst

example : Correct graphFirst.ctx defaultSchedule (source% graphFirst) scalarView (fun n _ => graphFirst.L n) :=
  graphFirst.correct
example : Correct claimsFirst.ctx defaultSchedule (source% claimsFirst) scalarView (fun n _ => claimsFirst.L n) :=
  claimsFirst.correct
example (v : Source.Val .nat) : Graph.selGraph graphFirst.sel graphFirst.body () v ↔
    Graph.selGraph claimsFirst.sel claimsFirst.body () v :=
  (graphFirst.graph_iff v).trans (claimsFirst.graph_iff v).symm

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G15Atom.atom_reader_nums' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Atom.atom_reader_nums
/--
info: 'Cleap.Bridge.G15Numbers.beside.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Numbers.beside.correct
/--
info: 'Cleap.Bridge.G15Numbers.fails.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Numbers.fails.correct
/--
info: 'Cleap.Bridge.G15Numbers.fails.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G15Numbers.fails.graph_iff

end Cleap.Bridge.G15Numbers
