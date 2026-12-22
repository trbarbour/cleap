import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Bridge.G9Client: the new shapes of step G9, requested by a client (criterion 1)

doc/TASK-G9.md, acceptance criterion 1: a minimal importing client requests each new shape through
the public commands, importing only the generator's pair route (`Cleap.Bridge.GraphGenPair`): no
proof about the queries, no comparison, no test namespace.

* **A deterministic dependent binding** (G9.2): `succ2` returns `(y, y + 1)` for every `y` at least
  the public pair's first field.
* **An unread failing binding** (T2): `unread` returns `(y, y)`; the failing binding adds nothing.
* **Three private binders** (G9.4): `three` returns `(a, b)` whenever `a + b + c` is at least the
  public pair's first field for some `c`.

C3's non-deterministic dependent binding has no generated claim in this step (REPORT-G9); its rule is
library (`Cleap.Bridge.ChoiceBind`). Each query takes the same commands: the source term, then the
graph with its public binders, its soundness and its coverage at the default schedule. The messages
are short (the default); each statement the client reads is named once below.
-/

namespace Cleap.Bridge.G9Client

open Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

set_option linter.unusedVariables false

/-- A public pair `p`, a private `y ≥ p.1`, and `z := succ y`; the result `(y, z)`. -/
@[logic] def succ2 : N × N :=
  let p : N × N := free; let y : N := free; let z : N := N.succ y; atom!(p.1 ≤ y) &> (y, z)

/--
info: succ2.sourceA: the answers of `Cleap.Bridge.G9Client.succ2` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; let z := y + 1; atom!(p.1 ≤ y) &> (y, z)
-/
#guard_msgs in
#logic_pair_source succ2
/--
info: #logic_graph Cleap.Bridge.G9Client.succ2: public input p : N × N; private bindings: free y; deterministic z
observation: the result, of type N × N
succ2.graph: the graph, relating each public input to the results it admits
succ2.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat (y + 1)) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph succ2 public p
/--
info: #logic_graph_sound Cleap.Bridge.G9Client.succ2:
  succ2.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  succ2.soundAtRead: the same, read through succ2.graph_iff
  the closed soundness is `Cleap.Bridge.G9Client.succ2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound succ2
/--
info: #logic_graph_covers Cleap.Bridge.G9Client.succ2 at `Cleap.Bridge.defaultSchedule`:
  succ2.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  succ2.coversAtRead: the same, read through succ2.graph_iff
  the closed coverage is `Cleap.Bridge.G9Client.succ2.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers succ2

example := @succ2.graph_iff
example := @succ2.soundAtRead
example := @succ2.coversAtRead

/-- A failing binding the body never reads. -/
@[logic] def unread : N × N :=
  let p : N × N := free; let y : N := free; let z : N := failed; atom!(p.1 ≤ y) &> (y, y)

/--
info: unread.sourceA: the answers of `Cleap.Bridge.G9Client.unread` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let y := free; let z := failed; atom!(p.1 ≤ y) &> (y, y)
-/
#guard_msgs in
#logic_pair_source unread
/--
info: #logic_graph Cleap.Bridge.G9Client.unread: public input p : N × N; private bindings: free y; always failing z
observation: the result, of type N × N
unread.graph: the graph, relating each public input to the results it admits
unread.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph unread public p
/--
info: #logic_graph_sound Cleap.Bridge.G9Client.unread:
  unread.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  unread.soundAtRead: the same, read through unread.graph_iff
  the closed soundness is `Cleap.Bridge.G9Client.unread.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound unread
/--
info: #logic_graph_covers Cleap.Bridge.G9Client.unread at `Cleap.Bridge.defaultSchedule`:
  unread.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  unread.coversAtRead: the same, read through unread.graph_iff
  the closed coverage is `Cleap.Bridge.G9Client.unread.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers unread

example := @unread.graph_iff
example := @unread.coversAtRead

/-- Three private numbers against one public field. -/
@[logic] def three : N × N :=
  let p : N × N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(p.1 ≤ a + b + c) &> (a, b)

/--
info: three.sourceA: the answers of `Cleap.Bridge.G9Client.three` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let a := free; let b := free; let c := free; atom!(p.1 ≤ a + b + c) &> (a, b)
-/
#guard_msgs in
#logic_pair_source three
/--
info: #logic_graph Cleap.Bridge.G9Client.three: public input p : N × N; private bindings: free a, b, c
observation: the result, of type N × N
three.graph: the graph, relating each public input to the results it admits
three.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ a b c, p₁ ≤ a + (b + c) ∧ v = Val.pair (Val.ofNat a) (Val.ofNat b) (nested existentials in binding order, one per private binder: a, b, c; step G9.1)
-/
#guard_msgs in
#logic_graph three public p
/--
info: #logic_graph_sound Cleap.Bridge.G9Client.three:
  three.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  three.soundAtRead: the same, read through three.graph_iff
  the closed soundness is `Cleap.Bridge.G9Client.three.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound three
/--
info: #logic_graph_covers Cleap.Bridge.G9Client.three at `Cleap.Bridge.defaultSchedule`:
  three.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  three.coversAtRead: the same, read through three.graph_iff
  the closed coverage is `Cleap.Bridge.G9Client.three.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers three

example := @three.graph_iff
example := @three.soundAt
example := @three.coversAt

end Cleap.Bridge.G9Client
