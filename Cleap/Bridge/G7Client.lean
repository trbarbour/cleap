import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Bridge.G7Client: the joint route, requested by a client (step G7, acceptance criterion 2)

doc/TASK-G7.md, acceptance criterion 2: a minimal importing client requests each new route through
the public commands, importing only the generator's pair route (`Cleap.Bridge.GraphGenPair`): no
proof about the queries, no comparison, no test namespace.

* **A public pair and a private number** (G7.2): `pq` returns `(y, y)` for every `y` at least the
  pair's first field.
* **A pair input and a number input** (G7.3), both public, in both binder orders: `mx` (the pair
  first) and `xm` (the number first).
* **A public number with a private pair** (G7.3, a pair result) and **a public pair with a private
  number result** (`pqN`).

Each query takes the same commands: the source term, then the graph with its public binders, its
soundness and its coverage at the default schedule. The messages are short (the default); each
statement the client reads is named once below, so a missing one fails the build.
-/

namespace Cleap.Bridge.G7Client

open Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

set_option linter.unusedVariables false

/-- A public pair `p`, a private number `y ≥ p.1`; the result `(y, y)`. -/
@[logic] def pq : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (y, y)

/--
info: pq.sourceA: the answers of `Cleap.Bridge.G7Client.pq` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; atom!(p.1 ≤ y) &> (y, y)
-/
#guard_msgs in
#logic_pair_source pq
/--
info: #logic_graph Cleap.Bridge.G7Client.pq: public input p : N × N; private bindings: free y
observation: the result, of type N × N
pq.graph: the graph, relating each public input to the results it admits
pq.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph pq public p
/--
info: #logic_graph_sound Cleap.Bridge.G7Client.pq:
  pq.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pq.soundAtRead: the same, read through pq.graph_iff
  the closed soundness is `Cleap.Bridge.G7Client.pq.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound pq
/--
info: #logic_graph_covers Cleap.Bridge.G7Client.pq at `Cleap.Bridge.defaultSchedule`:
  pq.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pq.coversAtRead: the same, read through pq.graph_iff
  the closed coverage is `Cleap.Bridge.G7Client.pq.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers pq

/-- A pair `p` and a number `x`, both public. -/
@[logic] def mx : N × N := let p : N × N := free; let x : N := free; atom!(x ≤ p.1) &> p

/--
info: mx.sourceA: the answers of `Cleap.Bridge.G7Client.mx` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let x := free; atom!(x ≤ p.1) &> p
-/
#guard_msgs in
#logic_pair_source mx
/--
info: #logic_graph Cleap.Bridge.G7Client.mx: public inputs p : N × N, x : N (in this order); private bindings: none
observation: the result, of type N × N
mx.graph: the graph, relating each public input to the results it admits
mx.graph_iff: at the input p₁, p₂, x, the result v is in the graph exactly when x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂)
-/
#guard_msgs in
#logic_graph mx public p x
/--
info: #logic_graph_sound Cleap.Bridge.G7Client.mx:
  mx.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  mx.soundAtRead: the same, read through mx.graph_iff
  mx.soundOfGraph: the closed soundness, by hiding the input
-/
#guard_msgs in
#logic_graph_sound mx
/--
info: #logic_graph_covers Cleap.Bridge.G7Client.mx at `Cleap.Bridge.defaultSchedule`:
  mx.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  mx.coversAtRead: the same, read through mx.graph_iff
  mx.coveredOfGraph: the closed coverage, by hiding the input
-/
#guard_msgs in
#logic_graph_covers mx

/-- The other order: a number `x`, then a pair `p`, both public. -/
@[logic] def xm : N × N := let x : N := free; let p : N × N := free; atom!(x ≤ p.1) &> p

/--
info: xm.sourceA: the answers of `Cleap.Bridge.G7Client.xm` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let p := free; atom!(x ≤ p.1) &> p
-/
#guard_msgs in
#logic_pair_source xm
/--
info: #logic_graph Cleap.Bridge.G7Client.xm: public inputs x : N, p : N × N (in this order); private bindings: none
observation: the result, of type N × N
xm.graph: the graph, relating each public input to the results it admits
xm.graph_iff: at the input x, p₁, p₂, the result v is in the graph exactly when x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂)
-/
#guard_msgs in
#logic_graph xm public x p
/--
info: #logic_graph_sound Cleap.Bridge.G7Client.xm:
  xm.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  xm.soundAtRead: the same, read through xm.graph_iff
  xm.soundOfGraph: the closed soundness, by hiding the input
-/
#guard_msgs in
#logic_graph_sound xm
/--
info: #logic_graph_covers Cleap.Bridge.G7Client.xm at `Cleap.Bridge.defaultSchedule`:
  xm.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  xm.coversAtRead: the same, read through xm.graph_iff
  xm.coveredOfGraph: the closed coverage, by hiding the input
-/
#guard_msgs in
#logic_graph_covers xm

/-- A public number `x`, a private pair `p` with `x ≤ p.1`; the result `p`. -/
@[logic] def nq : N × N := let x : N := free; let p : N × N := free; atom!(x ≤ p.1) &> p

/--
info: nq.sourceA: the answers of `Cleap.Bridge.G7Client.nq` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let p := free; atom!(x ≤ p.1) &> p
-/
#guard_msgs in
#logic_pair_source nq
/--
info: #logic_graph Cleap.Bridge.G7Client.nq: public input x : N; private bindings: free p
observation: the result, of type N × N
nq.graph: the graph, relating each public input to the results it admits
nq.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂, x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph nq public x
/--
info: #logic_graph_sound Cleap.Bridge.G7Client.nq:
  nq.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  nq.soundAtRead: the same, read through nq.graph_iff
  the closed soundness is `Cleap.Bridge.G7Client.nq.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound nq
/--
info: #logic_graph_covers Cleap.Bridge.G7Client.nq at `Cleap.Bridge.defaultSchedule`:
  nq.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  nq.coversAtRead: the same, read through nq.graph_iff
  the closed coverage is `Cleap.Bridge.G7Client.nq.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers nq

/-- A public pair `p`, a private number `y ≥ p.1`; the result `y`. -/
@[logic] def pqN : N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> y

/--
info: pqN.sourceA: the answers of `Cleap.Bridge.G7Client.pqN` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; atom!(p.1 ≤ y) &> y
-/
#guard_msgs in
#logic_pair_source pqN
/--
info: #logic_graph Cleap.Bridge.G7Client.pqN: public input p : N × N; private bindings: free y
observation: the result, of type N
pqN.graph: the graph, relating each public input to the results it admits
pqN.graph_iff: at the input p₁, p₂, the number v is in the graph exactly when p₁ ≤ v (on numbers: the private unknown is the result, removed by the one-point rule)
pqN.exists_iff: at the input p₁, p₂, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); pqN.endpoint_mem: there the result p₁ is one
-/
#guard_msgs in
#logic_graph pqN public p
/--
info: #logic_graph_sound Cleap.Bridge.G7Client.pqN:
  pqN.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  pqN.soundAtRead: the same, read through pqN.graph_iff
  the closed soundness is `Cleap.Bridge.G7Client.pqN.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound pqN
/--
info: #logic_graph_covers Cleap.Bridge.G7Client.pqN at `Cleap.Bridge.defaultSchedule`:
  pqN.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  pqN.coversAtRead: the same, read through pqN.graph_iff
  the closed coverage is `Cleap.Bridge.G7Client.pqN.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers pqN

/-! The statements the client reads: coverage and soundness as functions of the decoded inputs, in
source order (a pair as its two fields); the closed claims where every binder is public. -/

example := @pq.coversAt
example := @pq.soundAt
example := @mx.coversAt
example := @mx.soundAt
example := @xm.coversAt
example := @xm.soundAt
example := @nq.coversAt
example := @nq.soundAt
example := @pqN.coversAt
example := @pqN.soundAt
example := @mx.coveredOfGraph
example := @xm.soundOfGraph

end Cleap.Bridge.G7Client
