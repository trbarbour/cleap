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
Cleap.Bridge.E11Client.plus.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a result that is not built from the inputs (`recNat`)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph plus public x
/--
info: #logic_graph_sound Cleap.Bridge.E11Client.plus:
  plus.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
-/
#guard_msgs in
#logic_graph_sound plus
/--
info: #logic_graph_covers Cleap.Bridge.E11Client.plus at `Cleap.Bridge.defaultSchedule`:
  plus.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
-/
#guard_msgs in
#logic_graph_covers plus
/--
info: #logic_neg_table Cleap.Bridge.E11Client.plus: rules [guardAtom,
 letFree] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
a table selects roots: subproofs come from the library's rules ([guardAtom,
 guardProjAtom,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd]), enabled or not
checker: the library's table checker (a search by root, exact for the table at every input)
read from the graph's record: one public number at Cleap.Bridge.E11Client.plus.pub, of type Cleap.Bridge.E11Client.plus.pubTyped (the realisation, one free number at that root, is derived here: no joint readers exist)
claims: Cleap.Bridge.E11Client.plus.negSound (negSound), Cleap.Bridge.E11Client.plus.negCoversRules (coversRules), registered against Cleap.Bridge.E11Client.plus.negSpec, about the run Cleap.Bridge.E11Client.plus.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.E11Client.plus.negChecker,
 Cleap.Bridge.E11Client.plus.negQuery,
 Cleap.Bridge.E11Client.plus.negTable,
 Cleap.Bridge.E11Client.plus.negSpec,
 Cleap.Bridge.E11Client.plus.negRules,
 Cleap.Bridge.E11Client.plus.negRun,
 Cleap.Bridge.E11Client.plus.negSound,
 Cleap.Bridge.E11Client.plus.negCoversRules,
 Cleap.Bridge.E11Client.plus.reply]
-/
#guard_msgs in
#logic_neg_table plus rules [guardAtom, letFree]

/-- The two ground numerals agree: `num` (the runtime's) and `gn` (the pairing theory's). -/
theorem num_eq_gn : ∀ k, num k = gn k
  | 0 => rfl
  | k + 1 => by simp only [num, gn, num_eq_gn k]

/-- `num` reads back as its number. -/
example (k : Nat) : KicsLean.N.L.decode (num k) = some k := KicsLean.N.L.decode_num k

/-- The lift of the library's addition, by its library name. -/
example : Nat → N.L → N.L → N.L := Cleap.Std.add.L

end Cleap.Bridge.E11Client
