import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Bridge.G8Client: the new shapes of step G8, requested by a client (criterion 1)

doc/TASK-G8.md, acceptance criterion 1: a minimal importing client requests each new shape through
the public commands, importing only the generator's pair route (`Cleap.Bridge.GraphGenPair`): no
proof about the queries, no comparison, no test namespace.

* **C1**: `pqProj` returns `(p.1, y)` for every `y` at least the public pair's first field.
* **The other field**: `pqSnd` returns `(p.2, y)`.
* **Mixed public inputs** (T5): the pair, then a number, with the projected result (`mxB`).
* **All public**: `pqSwap` returns `(p.2, p.1)` on G4's route, with its readable `graph_iff`.
* **Two private binders** (G8.3): `two` returns `(y, z)` for every two private numbers whose sum
  is at least the public pair's first field.

Each query takes the same commands: the source term, then the graph with its public binders, its
soundness and its coverage at the default schedule. The messages are short (the default); each
statement the client reads is named once below, so a missing one fails the build.
-/

namespace Cleap.Bridge.G8Client

open Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

set_option linter.unusedVariables false

/-- A public pair `p`, a private number `y ≥ p.1`; the result `(p.1, y)`. -/
@[logic] def pqProj : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (p.1, y)

/--
info: pqProj.sourceA: the answers of `Cleap.Bridge.G8Client.pqProj` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; atom!(p.1 ≤ y) &> (p.1, y)
-/
#guard_msgs in
#logic_pair_source pqProj
/--
info: #logic_graph Cleap.Bridge.G8Client.pqProj: public input p : N × N; private bindings: free y
observation: the result, of type N × N
pqProj.graph: the graph, relating each public input to the results it admits
pqProj.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph pqProj public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Client.pqProj:
  pqProj.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pqProj.soundAtRead: the same, read through pqProj.graph_iff
  the closed soundness is `Cleap.Bridge.G8Client.pqProj.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound pqProj
/--
info: #logic_graph_covers Cleap.Bridge.G8Client.pqProj at `Cleap.Bridge.defaultSchedule`:
  pqProj.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pqProj.coversAtRead: the same, read through pqProj.graph_iff
  the closed coverage is `Cleap.Bridge.G8Client.pqProj.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers pqProj

/-- The other field: `(p.2, y)`. -/
@[logic] def pqSnd : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (p.2, y)

/--
info: pqSnd.sourceA: the answers of `Cleap.Bridge.G8Client.pqSnd` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; atom!(p.1 ≤ y) &> (p.2, y)
-/
#guard_msgs in
#logic_pair_source pqSnd
/--
info: #logic_graph Cleap.Bridge.G8Client.pqSnd: public input p : N × N; private bindings: free y
observation: the result, of type N × N
pqSnd.graph: the graph, relating each public input to the results it admits
pqSnd.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₂) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph pqSnd public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Client.pqSnd:
  pqSnd.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pqSnd.soundAtRead: the same, read through pqSnd.graph_iff
  the closed soundness is `Cleap.Bridge.G8Client.pqSnd.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound pqSnd
/--
info: #logic_graph_covers Cleap.Bridge.G8Client.pqSnd at `Cleap.Bridge.defaultSchedule`:
  pqSnd.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pqSnd.coversAtRead: the same, read through pqSnd.graph_iff
  the closed coverage is `Cleap.Bridge.G8Client.pqSnd.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers pqSnd

/-- A public pair and a public number, `y` private; the result `(p.1, y)`. -/
@[logic] def mxB : N × N :=
  let p : N × N := free; let x : N := free; let y : N := free; atom!(x + p.1 ≤ y) &> (p.1, y)

/--
info: mxB.sourceA: the answers of `Cleap.Bridge.G8Client.mxB` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let x := free; let y := free; atom!(x + p.1 ≤ y) &> (p.1, y)
-/
#guard_msgs in
#logic_pair_source mxB
/--
info: #logic_graph Cleap.Bridge.G8Client.mxB: public inputs p : N × N, x : N (in this order); private bindings: free y
observation: the result, of type N × N
mxB.graph: the graph, relating each public input to the results it admits
mxB.graph_iff: at the input p₁, p₂, x, the result v is in the graph exactly when ∃ y, x + p₁ ≤ y ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph mxB public p x
/--
info: #logic_graph_sound Cleap.Bridge.G8Client.mxB:
  mxB.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  mxB.soundAtRead: the same, read through mxB.graph_iff
  the closed soundness is `Cleap.Bridge.G8Client.mxB.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound mxB
/--
info: #logic_graph_covers Cleap.Bridge.G8Client.mxB at `Cleap.Bridge.defaultSchedule`:
  mxB.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  mxB.coversAtRead: the same, read through mxB.graph_iff
  the closed coverage is `Cleap.Bridge.G8Client.mxB.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers mxB

/-- All public: the fields swapped. -/
@[logic] def pqSwap : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> (p.2, p.1)

/--
info: pqSwap.sourceA: the answers of `Cleap.Bridge.G8Client.pqSwap` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(1 ≤ p.1) &> (p.2, p.1)
-/
#guard_msgs in
#logic_pair_source pqSwap
/--
info: #logic_graph Cleap.Bridge.G8Client.pqSwap: public input p : N × N; private bindings: none
observation: the result, of type N × N
pqSwap.graph: the graph, relating each public input to the results it admits
pqSwap.graph_iff: at the input (k, j), the result v is in the graph exactly when 1 ≤ k ∧ v = Val.pair (Val.ofNat j) (Val.ofNat k)
-/
#guard_msgs in
#logic_graph pqSwap public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Client.pqSwap:
  pqSwap.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pqSwap.soundOfGraph: the closed soundness, by hiding the input
  pqSwap.soundAtRead: the same, read through pqSwap.graph_iff
-/
#guard_msgs in
#logic_graph_sound pqSwap
/--
info: #logic_graph_covers Cleap.Bridge.G8Client.pqSwap at `Cleap.Bridge.defaultSchedule`:
  pqSwap.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pqSwap.coveredOfGraph: the closed coverage, by hiding the input
  pqSwap.coversAtRead: the same, read through pqSwap.graph_iff
-/
#guard_msgs in
#logic_graph_covers pqSwap

/-! The statements the client reads. -/

example := @pqProj.coversAt
example := @pqProj.soundAt
example := @pqSnd.coversAt
example := @pqSnd.soundAt
example := @mxB.coversAt
example := @mxB.soundAt
example := @pqSwap.graph_iff
example := @pqSwap.coveredOfGraph

/-- Two private numbers `y`, `z` with `p.1 ≤ y + z`; the result `(y, z)`. -/
@[logic] def two : N × N :=
  let p : N × N := free; let y : N := free; let z : N := free; atom!(p.1 ≤ y + z) &> (y, z)

/--
info: two.sourceA: the answers of `Cleap.Bridge.G8Client.two` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; let z := free; atom!(p.1 ≤ y + z) &> (y, z)
-/
#guard_msgs in
#logic_pair_source two
/--
info: #logic_graph Cleap.Bridge.G8Client.two: public input p : N × N; private bindings: free y, z
observation: the result, of type N × N
two.graph: the graph, relating each public input to the results it admits
two.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y z, p₁ ≤ y + z ∧ v = Val.pair (Val.ofNat y) (Val.ofNat z) (nested existentials in binding order, one per private binder: y, z; step G9.1)
-/
#guard_msgs in
#logic_graph two public p
/--
info: #logic_graph_sound Cleap.Bridge.G8Client.two:
  two.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  two.soundAtRead: the same, read through two.graph_iff
  the closed soundness is `Cleap.Bridge.G8Client.two.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound two
/--
info: #logic_graph_covers Cleap.Bridge.G8Client.two at `Cleap.Bridge.defaultSchedule`:
  two.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  two.coversAtRead: the same, read through two.graph_iff
  the closed coverage is `Cleap.Bridge.G8Client.two.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers two

example := @two.soundAt
example := @two.coversAt

end Cleap.Bridge.G8Client
