import Cleap.Bridge.G12Claims
import Cleap.Bridge.GraphTele

/-!
# Cleap.Bridge.G17Behind: an unknown bound behind a guard (step G17.2)

Tests of doc/TASK-G17.md E6 to E8: T6 and T7, and the projections with no guard in front (T5). `below` lists where each
unknown is bound; the source theorem's term is what tells one place from another.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

set_option guard_msgs.diff false

namespace Cleap.Bridge.G17Behind

@[logic] def slow : N → N
  | N.zero => N.zero
  | N.succ n => slow n

/-! ## T6: where the unknown stands -/

/-- Behind the guard, and in the result. -/
@[logic] def behind : N × N :=
  let p : N × N := free; atom!(p.1 ≤ 2) &> (let x : N := free; (p.1, x))

/-- **Between two guards**, the second of which reads it. -/
@[logic] def between : N × N :=
  let p : N × N := free; atom!(p.1 ≤ 2) &> (let x : N := free; atom!(x ≤ p.1) &> (x, p.2))

/-- Behind both. -/
@[logic] def behindTwo : N × N :=
  let p : N × N := free; atom!(p.1 ≤ 2) &> atom!(p.2 ≤ 1) &> (let x : N := free; (x, p.2))

/-- **With the name of an outer one**: the inner `x` is another unknown. -/
@[logic] def shadow : N × N :=
  let x : N := free; atom!(x ≤ 1) &> (let y : N := x; let x : N := free; atom!(2 ≤ x) &> (y, x))

/-- An unknown pair, and an atom on its fields. -/
@[logic] def pairBehind : N × N :=
  let x : N := free; atom!(x ≤ 1) &> (let q : N × N := free; atom!(q.1 ≤ q.2) &> (x, q.2))

/-- An unknown pair that is opened there. -/
@[logic] def openBehind : N × N :=
  let x : N := free; atom!(x ≤ 1) &> (let q : N × N := free; match q with | (a, b) => atom!(a ≤ b) &> (b, x))

/-- The unknown pair itself is the result. -/
@[logic] def whole : N × N := let x : N := free; atom!(x ≤ 1) &> (let q : N × N := free; q)

/-- Two unknowns behind one guard, one of them never used. -/
@[logic] def twoBehind : N × N :=
  let x : N := free; atom!(x ≤ 1) &> (let y : N := free; let _z : N := free; atom!(y ≤ x) &> (y, y))

/-- With a public number. -/
@[logic] def pub : N × N :=
  let n : N := free; atom!(n ≤ 3) &> (let x : N := free; atom!(x ≤ n) &> (n, x))

/-- **Behind a guard that fails**: the condition is false whatever stands behind it. -/
@[logic] def fails : N × N :=
  let c : N := zero; atom!(1 ≤ c) &> (let x : N := free; (x, x))

/-- The same, with a number behind the guard that no run finishes. -/
@[logic] def failsSlow : N × N :=
  let c : N := zero; atom!(1 ≤ c) &> (let x : N := free; let z : N := slow x; (z, x))

/-- A number is the result. -/
@[logic] def number : N := let x : N := free; atom!(x ≤ 1) &> (let y : N := free; atom!(y ≤ x) &> y)

/-! ## T7: a guard that is part of the result, and the unknown in front of it -/

@[logic] def inResult : N × N :=
  let p : N × N := free; atom!(1 ≤ p.1) &> (let x : N := free; atom!(x ≤ p.2) &> (x, p.1))

/-- The mutant of `inResult`: the unknown in front of the guards. -/
@[logic] def inFront : N × N :=
  let p : N × N := free; let x : N := free; atom!(1 ≤ p.1) &> atom!(x ≤ p.2) &> (x, p.1)

/-! ## T5: projections with no guard in front -/

@[logic] def sw : N × N := let q : N × N := free; (q.2, q.1)
@[logic] def swM : N × N := let q : N × N := free; match q with | (a, b) => (b, a)
@[logic] def one : N := let q : N × N := free; q.1
@[logic] def oneM : N := let q : N × N := free; match q with | (a, _) => a

/-- Behind a guard, below a successor. -/
@[logic] def sucs : N × N := let q : N × N := free; atom!(q.1 ≤ 2) &> (succ q.1, succ (succ q.2))

/--
info: behind.sourceA: the answers of `Cleap.Bridge.G17Behind.behind` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ 2) &> (let x := free; (p.1, x))
-/
#guard_msgs in #logic_pair_source behind
/--
info: #logic_graph Cleap.Bridge.G17Behind.behind: no public input; private bindings: free p
observation: the result, of type N × N
behind.graph: the graph, the results the query admits
behind.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 2 ∧ ∃ x, v = Val.pair (Val.ofNat p₁) (Val.ofNat x) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph behind
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.behind (from its source theorem behind.sourceA):
  certified: behind.certified
  sound: behind.sound
  covered: behind.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: behind.correct
-/
#guard_msgs in #logic_derive_claims behind

/--
info: between.sourceA: the answers of `Cleap.Bridge.G17Behind.between` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ 2) &> (let x := free; atom!(x ≤ p.1) &> (x, p.2))
-/
#guard_msgs in #logic_pair_source between
/--
info: #logic_graph Cleap.Bridge.G17Behind.between: no public input; private bindings: free p
observation: the result, of type N × N
between.graph: the graph, the results the query admits
between.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 2 ∧ ∃ x, x ≤ p₁ ∧ v = Val.pair (Val.ofNat x) (Val.ofNat p₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph between
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.between (from its source theorem between.sourceA):
  certified: between.certified
  sound: between.sound
  covered: between.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: between.correct
-/
#guard_msgs in #logic_derive_claims between

/--
info: behindTwo.sourceA: the answers of `Cleap.Bridge.G17Behind.behindTwo` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ 2) &> (atom!(p.2 ≤ 1) &> (let x := free; (x, p.2)))
-/
#guard_msgs in #logic_pair_source behindTwo
/--
info: #logic_graph Cleap.Bridge.G17Behind.behindTwo: no public input; private bindings: free p
observation: the result, of type N × N
behindTwo.graph: the graph, the results the query admits
behindTwo.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, p₁ ≤ 2 ∧ p₂ ≤ 1 ∧ ∃ x, v = Val.pair (Val.ofNat x) (Val.ofNat p₂) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph behindTwo
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.behindTwo (from its source theorem behindTwo.sourceA):
  certified: behindTwo.certified
  sound: behindTwo.sound
  covered: behindTwo.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: behindTwo.correct
-/
#guard_msgs in #logic_derive_claims behindTwo

/--
info: shadow.sourceA: the answers of `Cleap.Bridge.G17Behind.shadow` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 1) &> (let y := x; let x_1 := free; atom!(2 ≤ x_1) &> (y, x_1))
-/
#guard_msgs in #logic_pair_source shadow
/--
info: #logic_graph Cleap.Bridge.G17Behind.shadow: no public input; private bindings: free x
observation: the result, of type N × N
shadow.graph: the graph, the results the query admits
shadow.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ ∃ y, 2 ≤ y ∧ v = Val.pair (Val.ofNat x) (Val.ofNat y) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in #logic_graph shadow
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.shadow (from its source theorem shadow.sourceA):
  certified: shadow.certified
  sound: shadow.sound
  covered: shadow.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: shadow.correct
-/
#guard_msgs in #logic_derive_claims shadow

/--
info: pairBehind.sourceA: the answers of `Cleap.Bridge.G17Behind.pairBehind` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 1) &> (let q := free; atom!(q.1 ≤ q.2) &> (x, q.2))
-/
#guard_msgs in #logic_pair_source pairBehind
/--
info: #logic_graph Cleap.Bridge.G17Behind.pairBehind: no public input; private bindings: free x
observation: the result, of type N × N
pairBehind.graph: the graph, the results the query admits
pairBehind.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ ∃ x₁ x₂, x₁ ≤ x₂ ∧ v = Val.pair (Val.ofNat x) (Val.ofNat x₂) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in #logic_graph pairBehind
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.pairBehind (from its source theorem pairBehind.sourceA):
  certified: pairBehind.certified
  sound: pairBehind.sound
  covered: pairBehind.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: pairBehind.correct
-/
#guard_msgs in #logic_derive_claims pairBehind

/--
info: openBehind.sourceA: the answers of `Cleap.Bridge.G17Behind.openBehind` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 1) &> (let q := free; match q with | (a, b) => atom!(a ≤ b) &> (b, x))
-/
#guard_msgs in #logic_pair_source openBehind
/--
info: #logic_graph Cleap.Bridge.G17Behind.openBehind: no public input; private bindings: free x
observation: the result, of type N × N
openBehind.graph: the graph, the results the query admits
openBehind.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ ∃ x₁ x₂, x₁ ≤ x₂ ∧ v = Val.pair (Val.ofNat x₂) (Val.ofNat x) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in #logic_graph openBehind
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.openBehind (from its source theorem openBehind.sourceA):
  certified: openBehind.certified
  sound: openBehind.sound
  covered: openBehind.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: openBehind.correct
-/
#guard_msgs in #logic_derive_claims openBehind

/--
info: whole.sourceA: the answers of `Cleap.Bridge.G17Behind.whole` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 1) &> (let q := free; q)
-/
#guard_msgs in #logic_pair_source whole
/--
info: #logic_graph Cleap.Bridge.G17Behind.whole: no public input; private bindings: free x
observation: the result, of type N × N
whole.graph: the graph, the results the query admits
whole.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ ∃ x₁ x₂, v = Val.pair (Val.ofNat x₁) (Val.ofNat x₂) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in #logic_graph whole
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.whole (from its source theorem whole.sourceA):
  certified: whole.certified
  sound: whole.sound
  covered: whole.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: whole.correct
-/
#guard_msgs in #logic_derive_claims whole

/--
info: twoBehind.sourceA: the answers of `Cleap.Bridge.G17Behind.twoBehind` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 1) &> (let y := free; let n := free; atom!(y ≤ x) &> (y, y))
-/
#guard_msgs in #logic_pair_source twoBehind
/--
info: #logic_graph Cleap.Bridge.G17Behind.twoBehind: no public input; private bindings: free x
observation: the result, of type N × N
twoBehind.graph: the graph, the results the query admits
twoBehind.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ ∃ y, y ≤ x ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in #logic_graph twoBehind
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.twoBehind (from its source theorem twoBehind.sourceA):
  certified: twoBehind.certified
  sound: twoBehind.sound
  covered: twoBehind.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: twoBehind.correct
-/
#guard_msgs in #logic_derive_claims twoBehind

/--
info: pub.sourceA: the answers of `Cleap.Bridge.G17Behind.pub` are exactly the observations of its source term (joint reading), registered as `source`:
  let n := free; atom!(n ≤ 3) &> (let x := free; atom!(x ≤ n) &> (n, x))
-/
#guard_msgs in #logic_pair_source pub
/--
info: #logic_graph Cleap.Bridge.G17Behind.pub: public input n : N; private bindings: none
observation: the result, of type N × N
pub.graph: the graph, relating each public input to the results it admits
pub.graph_iff: at the input n, the result v is in the graph exactly when n ≤ 3 ∧ ∃ x, x ≤ n ∧ v = Val.pair (Val.ofNat n) (Val.ofNat x)
-/
#guard_msgs in #logic_graph pub public n
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.pub (from its source theorem pub.sourceA):
  certified: pub.certified
  sound: pub.sound
  covered: pub.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: pub.correct
-/
#guard_msgs in #logic_derive_claims pub

/--
info: fails.sourceA: the answers of `Cleap.Bridge.G17Behind.fails` are exactly the observations of its source term (joint reading), registered as `source`:
  let c := 0; atom!(1 ≤ c) &> (let x := free; (x, x))
-/
#guard_msgs in #logic_pair_source fails
/--
info: #logic_graph Cleap.Bridge.G17Behind.fails: no public input; private bindings: deterministic c
observation: the result, of type N × N
fails.graph: the graph, the results the query admits
fails.graph_iff: the result v is in the graph exactly when 1 ≤ 0 ∧ ∃ x, v = Val.pair (Val.ofNat x) (Val.ofNat x)
-/
#guard_msgs in #logic_graph fails
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.fails (from its source theorem fails.sourceA):
  certified: fails.certified
  sound: fails.sound
  covered: fails.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: fails.correct
-/
#guard_msgs in #logic_derive_claims fails

/--
info: number.sourceA: the answers of `Cleap.Bridge.G17Behind.number` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; atom!(x ≤ 1) &> (let y := free; atom!(y ≤ x) &> y)
-/
#guard_msgs in #logic_pair_source number
/--
info: #logic_graph Cleap.Bridge.G17Behind.number: no public input; private bindings: free x
observation: the result, of type N
number.graph: the graph, the results the query admits
number.graph_iff: the result v is in the graph exactly when ∃ x, x ≤ 1 ∧ ∃ y, y ≤ x ∧ v = Val.ofNat y (nested existentials in binding order, one per private binder: x; step G9.1)
-/
#guard_msgs in #logic_graph number
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.number (from its source theorem number.sourceA):
  certified: number.certified
  sound: number.sound
  covered: number.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: number.correct
-/
#guard_msgs in #logic_derive_claims number

/--
info: inResult.sourceA: the answers of `Cleap.Bridge.G17Behind.inResult` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(1 ≤ p.1) &> (let x := free; atom!(x ≤ p.2) &> (x, p.1))
-/
#guard_msgs in #logic_pair_source inResult
/--
info: #logic_graph Cleap.Bridge.G17Behind.inResult: no public input; private bindings: free p
observation: the result, of type N × N
inResult.graph: the graph, the results the query admits
inResult.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂, 1 ≤ p₁ ∧ ∃ x, x ≤ p₂ ∧ v = Val.pair (Val.ofNat x) (Val.ofNat p₁) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections; step G9.1)
-/
#guard_msgs in #logic_graph inResult
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.inResult (from its source theorem inResult.sourceA):
  certified: inResult.certified
  sound: inResult.sound
  covered: inResult.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: inResult.correct
-/
#guard_msgs in #logic_derive_claims inResult

/--
info: inFront.sourceA: the answers of `Cleap.Bridge.G17Behind.inFront` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let x := free; atom!(1 ≤ p.1) &> (atom!(x ≤ p.2) &> (x, p.1))
-/
#guard_msgs in #logic_pair_source inFront
/--
info: #logic_graph Cleap.Bridge.G17Behind.inFront: no public input; private bindings: free p, x
observation: the result, of type N × N
inFront.graph: the graph, the results the query admits
inFront.graph_iff: the result v is in the graph exactly when ∃ p₁ p₂ x, 1 ≤ p₁ ∧ x ≤ p₂ ∧ v = Val.pair (Val.ofNat x) (Val.ofNat p₁) (nested existentials in binding order, one per private binder: the pair p as p₁, p₂, shared by its projections, x; step G9.1)
-/
#guard_msgs in #logic_graph inFront
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.inFront (from its source theorem inFront.sourceA):
  certified: inFront.certified
  sound: inFront.sound
  covered: inFront.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: inFront.correct
-/
#guard_msgs in #logic_derive_claims inFront

/--
info: sw.source: the answers of `Cleap.Bridge.G17Behind.sw` are exactly the observations of its source term, registered as `source`:
  let q := free; (q.2, q.1)
-/
#guard_msgs in #logic_pair_source sw
/--
info: #logic_graph Cleap.Bridge.G17Behind.sw: no public input; private bindings: free q
observation: the result, of type N × N
sw.graph: the graph, the results the query admits
sw.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, v = Val.pair (Val.ofNat q₂) (Val.ofNat q₁) (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph sw
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.sw (from its source theorem sw.sourceA):
  certified: sw.certified
  sound: sw.sound
  covered: sw.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: sw.correct
-/
#guard_msgs in #logic_derive_claims sw

/--
info: swM.source: the answers of `Cleap.Bridge.G17Behind.swM` are exactly the observations of its source term, registered as `source`:
  let q := free; match q with | (a, b) => (b, a)
-/
#guard_msgs in #logic_pair_source swM
/--
info: #logic_graph Cleap.Bridge.G17Behind.swM: no public input; private bindings: free q
observation: the result, of type N × N
swM.graph: the graph, the results the query admits
swM.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, v = Val.pair (Val.ofNat q₂) (Val.ofNat q₁) (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph swM
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.swM (from its source theorem swM.sourceA):
  certified: swM.certified
  sound: swM.sound
  covered: swM.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: swM.correct
-/
#guard_msgs in #logic_derive_claims swM

/--
info: one.source: the answers of `Cleap.Bridge.G17Behind.one` are exactly the observations of its source term, registered as `source`:
  let q := free; q.1
-/
#guard_msgs in #logic_pair_source one
/--
info: #logic_graph Cleap.Bridge.G17Behind.one: no public input; private bindings: free q
observation: the result, of type N
one.graph: the graph, the results the query admits
one.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, v = Val.ofNat q₁ (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph one
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.one (from its source theorem one.sourceA):
  certified: one.certified
  sound: one.sound
  covered: one.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: one.correct
-/
#guard_msgs in #logic_derive_claims one

/--
info: oneM.source: the answers of `Cleap.Bridge.G17Behind.oneM` are exactly the observations of its source term, registered as `source`:
  let q := free; match q with | (a, n) => a
-/
#guard_msgs in #logic_pair_source oneM
/--
info: #logic_graph Cleap.Bridge.G17Behind.oneM: no public input; private bindings: free q
observation: the result, of type N
oneM.graph: the graph, the results the query admits
oneM.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, v = Val.ofNat q₁ (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph oneM
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.oneM (from its source theorem oneM.sourceA):
  certified: oneM.certified
  sound: oneM.sound
  covered: oneM.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: oneM.correct
-/
#guard_msgs in #logic_derive_claims oneM

/--
info: sucs.sourceA: the answers of `Cleap.Bridge.G17Behind.sucs` are exactly the observations of its source term (joint reading), registered as `source`:
  let q := free; atom!(q.1 ≤ 2) &> (q.1 + 1, q.2 + 2)
-/
#guard_msgs in #logic_pair_source sucs
/--
info: #logic_graph Cleap.Bridge.G17Behind.sucs: no public input; private bindings: free q
observation: the result, of type N × N
sucs.graph: the graph, the results the query admits
sucs.graph_iff: the result v is in the graph exactly when ∃ q₁ q₂, q₁ ≤ 2 ∧ v = Val.pair (Val.ofNat (q₁ + 1)) (Val.ofNat (q₂ + 2)) (the existential form: the private pair contributes two numbers, q₁ and q₂, shared by every projection of it)
-/
#guard_msgs in #logic_graph sucs
/--
info: #logic_derive_claims Cleap.Bridge.G17Behind.sucs (from its source theorem sucs.sourceA):
  certified: sucs.certified
  sound: sucs.sound
  covered: sucs.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: sucs.correct
-/
#guard_msgs in #logic_derive_claims sucs

/-! ## What the graphs and the programs say -/

/-- **T6**: behind a guard that fails there is no result. -/
theorem fails_none (v : Val (.pair .nat .nat)) : ¬ Graph.selGraph fails.sel fails.body () v := by
  rw [fails.graph_iff v]
  exact fun h => absurd h.1 (by decide)

/-- **Nothing behind it is looked at**: at fuel 0 what stands there is cut, and the program means a failure. -/
theorem failsSlow_semA (σ : KicsLean.Valuation) :
    KicsLean.JointSem.semA (β := N × N) σ (failsSlow.L 0 KicsLean.Supply.root) = .fail :=
  G16Guards.semA_hidden σ _ (a := ⟨[], 1, .le⟩) (show false ≠ true from Bool.false_ne_true) _

/-- What stands there, at fuel 0: a search for the end of the unknown, which every alternative cuts. -/
theorem failsSlow_behind : failsSlow.L 0 KicsLean.Supply.root =
    G16Guards.below [.guard (.prog [0]) ⟨[], 1, .le⟩, .unknown [1]]
      (Prod.L.mk (slow.L 0 (.hole (.prog [1]))) (.hole (.prog [1]))) := rfl

/-- **An inner unknown with an outer one's name is another**: no result of `shadow` has equal fields. -/
theorem shadow_apart (a : Nat) : ¬ Graph.selGraph shadow.sel shadow.body () ((Val.ofNat a).pair (Val.ofNat a)) := by
  rw [shadow.graph_iff]
  rintro ⟨x, hx, y, hy, h⟩
  have h₁ := Cleap.Bridge.GraphRead.ofNat_eq_iff _ _ |>.mp (congrArg (fun | .pair a _ => a | .bot => .bot) h)
  have h₂ := Cleap.Bridge.GraphRead.ofNat_eq_iff _ _ |>.mp (congrArg (fun | .pair _ b => b | .bot => .bot) h)
  omega

/-- **T7, the graph doesn't tell the two places apart**: a result, an unknown and a condition commute. -/
theorem places_same_graph (v : Val (.pair .nat .nat)) :
    Graph.selGraph inResult.sel inResult.body () v ↔ Graph.selGraph inFront.sel inFront.body () v := by
  rw [inResult.graph_iff v, inFront.graph_iff v]
  exact ⟨fun ⟨p, q, h, x, hx, e⟩ => ⟨p, q, x, h, hx, e⟩, fun ⟨p, q, x, h, hx, e⟩ => ⟨p, q, h, x, hx, e⟩⟩

/-- **Nor does the key equation**: a binding runs nothing, so the program is also the list of layers with the unknown in
front of both guards. -/
theorem places_same_program (n : Nat) (g₁ g₂ : KicsLean.ID) (a₁ a₂ : KicsLean.LinAtom) (q : List Nat)
    (t : Prod.L Cleap.Std.N.L Cleap.Std.N.L)
    (h : inResult.L n KicsLean.Supply.root = G16Guards.below [.guard g₁ a₁, .unknown q, .guard g₂ a₂] t) :
    inResult.L n KicsLean.Supply.root = G16Guards.below [.unknown q, .guard g₁ a₁, .guard g₂ a₂] t := h

/-- **T7, the source theorem does**: its term has the binding behind the guard. -/
theorem places_apart : (source% inResult) ≠ (source% inFront) := by
  intro h; cases h

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.G17Behind.between.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms between.correct
/--
info: 'Cleap.Bridge.G17Behind.between.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms between.graph_iff
/--
info: 'Cleap.Bridge.G17Behind.failsSlow_semA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms failsSlow_semA
/--
info: 'Cleap.Bridge.G17Unknown.RCX.unknown' depends on axioms: [propext]
-/
#guard_msgs in #print axioms G17Unknown.RCX.unknown
/--
info: 'Cleap.Bridge.G17Unknown.RCX.guard' does not depend on any axioms
-/
#guard_msgs in #print axioms G17Unknown.RCX.guard
/--
info: 'Cleap.Bridge.Graph.graphCovers_of_tele_scoped' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Graph.graphCovers_of_tele_scoped

end Cleap.Bridge.G17Behind
