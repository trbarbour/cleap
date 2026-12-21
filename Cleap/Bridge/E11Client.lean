import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add
import Cleap.Std.Ground
import KicsLean.Numerals

/-!
# Cleap.Bridge.E11Client: a client that names the number's library constants (step E11.3, T3)

doc/TASK-E11.md T3. A minimal client: it imports library modules only (the graph and negative-table
commands, the addition, the ground numbers), names `N`, `num`, `add` and `gn` at their library homes,
and runs M1's commands (`#logic_graph … public`, `_sound`, `_covers`, `#logic_neg_table`) on a query
that calls the library's addition. Until step E11.3, `num` and `add` were reachable only under test
names (`KicsLean.Tests.Milestone.num`, `Cleap.Tests.Constraints.add`).

`add` is a logic definition: it has no plain constant at its public name (only its lift
`Cleap.Std.add.L`, its group and its skeleton), so `open Cleap.Std (add)` is refused and a client
writes `Cleap.Std.add`, or opens the whole namespace.
-/

open Cleap.Std (N gn)
open KicsLean (num)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.E11Client

/-- **The query**: public `x`, private `y` with `y ≤ 2`, returning `x + y` by the library's addition. -/
@[logic] def plus : N := let x : N := free; let y : N := free; atom!(y ≤ 2) &> Cleap.Std.add x y

/--
info: #logic_graph Cleap.Bridge.E11Client.plus: public input x : N; private unknowns: y
observation: the result, of type N
plus.graph: the graph, relating each public input to the results it admits
plus.graph_iff: at the input x, the result v is in the graph exactly when ∃ y, y ≤ 2 ∧ v = Val.ofNat (x + y) (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph plus public x
/--
info: #logic_graph_sound Cleap.Bridge.E11Client.plus:
  plus.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  plus.soundAtRead: the same, read through plus.graph_iff
-/
#guard_msgs in
#logic_graph_sound plus
/--
info: #logic_graph_covers Cleap.Bridge.E11Client.plus at `Cleap.Bridge.defaultSchedule`:
  plus.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  plus.coversAtRead: the same, read through plus.graph_iff
-/
#guard_msgs in
#logic_graph_covers plus
-- The negative table's report belongs to the negative steps (A3, R3); this client only runs it.
#guard_msgs (drop info) in
#logic_neg_table plus rules [guardAtom, letFree]

/-- The two ground numerals agree: `num` (the runtime's) and `gn` (the pairing theory's). Since step
E12.2 `gn` is a synonym of `num`, so the proof is `rfl`; until then it was by induction. -/
theorem num_eq_gn : ∀ k, num k = gn k := fun _ => rfl

/-- `num` reads back as its number. -/
example (k : Nat) : KicsLean.N.L.decode (num k) = some k := KicsLean.N.L.decode_num k

/-- The lift of the library's addition, by its library name. -/
example : Nat → N.L → N.L → N.L := Cleap.Std.add.L

end Cleap.Bridge.E11Client
