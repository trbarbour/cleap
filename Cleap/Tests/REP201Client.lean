import Cleap.Bridge.REP201Paths
import Cleap.Tests.REP190Client
import Cleap.Tests.REP201Queries

/-!
# Cleap.Tests.REP201Client: the paths of `callingDeep` with both inputs unknown (step REP201)

doc/TASK-LEAN-AFTER-1570.md, "REP201"; `Cleap/Bridge/REP201Paths.lean`; doc/reports/REPORT-REP201.md. The text is step REP190's, written by hand.

1. **`anyDeep_ask`**: the generated query is the program of that text. So **`between`**, **`failures`** and **`exact`** hold for it,
   for every number, fuel and budget.
2. The counts for the numbers 0 to 3 by fuel and by budget, with cuts, failures and waiting paths apart. The fuel from which on
   nothing is cut is sharp. A number that stands twice.
3. **The 4 and the 15** of step REP179, from step REP190's paths and from those of `anyDeep`.
4. **The label**: `clash` gives the number's own unknown as the bit, and the counts are wrong. `low` is called at the label 0, and they
   are right.
-/

namespace Cleap.Tests.REP201Client

open Cleap.REP201
open Cleap.REP190 (place unknown bitOf)
open Cleap.REP76 (isTest IsTest)
open Cleap.Tests.REP157Queries
open Cleap.Tests.REP157Client (gatedT)
open Cleap.Tests.REP168Client (gate domain)
open Cleap.Tests.REP178Queries
open Cleap.Tests.REP190Client (deepT callingDeep_follows anyGated_ask)
open Cleap.Tests.REP201Queries
open KicsLean (ID Supply)

/-! ## The query -/

/-- **The call in `anyDeep`**: at the label 2, with the draw at the label 1 as its bit. -/
def call : Ask 1 := ⟨deepT, 2, fun _ => .inr 1⟩

/-- What the generated query is at the fuel `n`. -/
abbrev query (n : Nat) : REP157.Bit := (anyDeep.L n Supply.root).toRef

/-- **The generated query is the program of the text**, at every fuel. -/
theorem anyDeep_ask (n : Nat) : query n = call.ask unknown n Supply.root :=
  ((isTest anyDeep.M1.G : IsTest anyDeep.M1.L) n _ _ _).trans (congrArg (REP31.test .true .false n)
    (callingDeep_follows n (Supply.site 2 Supply.root) (.hole (.prog place)) fun _ => .hole (.prog [1])))

theorem free (d : Nat) : Free call.plain d := (free_iff _ d).mpr fun _ _ h => by cases h; decide

theorem reads (d n : Nat) : Reads call.plain d (query n) := anyDeep_ask n ▸ Ask.reads (free d) n

/-- **For every number, fuel and budget**: the answers and what is open bound the solutions. -/
theorem between (d n budget : Nat) (v : Bool) : call.plain.mass d (says (query n) budget v) ≤ call.plain.ways d v ∧
    call.plain.ways d v ≤ call.plain.mass d (says (query n) budget v) + call.plain.mass d (opens (query n) budget) :=
  answers_between (free d) (reads d n) v

/-- And the failures. -/
theorem failures (d n budget : Nat) : call.plain.mass d (fails (query n) budget) ≤ (call.plain.dead d).mass ∧
    (call.plain.dead d).mass ≤ call.plain.mass d (fails (query n) budget) + call.plain.mass d (opens (query n) budget) :=
  failed_between (free d) (reads d n)

/-- **From the fuel `found d` on no path for `d` is cut**, at any budget. It is 1 for the number 0, and `d + 2` for the others. -/
theorem uncut (d n budget : Nat) (h : deepT.found d ≤ n) : call.plain.mass d (cuts (query n) budget) = 0 :=
  anyDeep_ask n ▸ Ask.cut_none (free d) h budget

/-! ## The counts for a list of numbers -/

/-- On the paths of a round: the assignments for `true` and for `false`, those that fail, those that are cut, and those that wait. -/
def counts (a : REP168.Ask 1) (t : REP157.Bit) (ds : List Nat) (budget : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (a.massAll ds (says t budget true), a.massAll ds (says t budget false), a.massAll ds (fails t budget),
    a.massAll ds (cuts t budget), a.massAll ds (REP24.round t budget).2)

/-- **Fuel.** The 30 assignments for 0 to 3 are shared out at every fuel. At fuel 5 none is cut. -/
theorem fuels : [0, 1, 2, 3, 4, 5, 6].map (fun n => counts call.plain (query n) domain 400) =
    [(0, 0, 0, 30, 0), (1, 1, 0, 28, 0), (1, 8, 14, 7, 0), (2, 8, 17, 3, 0), (3, 8, 18, 1, 0), (4, 8, 18, 0, 0), (4, 8, 18, 0, 0)] := by
  decide +kernel

/-- **`found` is sharp**: one unit less cuts a path for each of the numbers 0 to 3. -/
theorem sharp : [0, 1, 2, 3].map deepT.found = [1, 3, 4, 5] ∧
    [0, 1, 2, 3].map (fun d => call.plain.mass d (cuts (query (deepT.found d - 1)) 400)) = [2, 1, 1, 1] := by decide +kernel

/-- **Budget.** What waits isn't cut and hasn't failed. -/
theorem budgets : [0, 3, 4, 5, 8, 20].map (counts call.plain (query 5) domain) =
    [(0, 0, 0, 0, 30), (0, 0, 0, 0, 30), (0, 1, 0, 0, 29), (1, 1, 0, 0, 28), (1, 8, 14, 0, 7), (4, 8, 18, 0, 0)] := by decide +kernel

/-- What the text gives for each number: `true`, `false` and failures. -/
theorem by_number : domain.map (fun d => (call.plain.ways d true, call.plain.ways d false, (call.plain.dead d).mass)) =
    [(1, 1, 0), (1, 1, 2), (1, 2, 5), (1, 4, 11)] := by decide +kernel

/-- **One search for the list is exact, by the theorem.** The runtime's flag says that something was cut, for a larger number. -/
theorem exact : call.plain.massAll domain (says (query 5) 400 true) = call.plain.total domain true ∧
    call.plain.total domain true = 4 ∧ call.plain.total domain false = 8 ∧
    (KicsLean.searchAt (fun n s => (anyDeep.L n s).toRef) 5 400).flags.narrowingCut = true :=
  ⟨total_exact true (fun d _ => free d) (fun d _ => reads d 5) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

abbrev t : Option Bool := some true
abbrev f : Option Bool := some false

/-- **The tags of the paths.** The first bit is the argument, and the others are the draws. A path for `false` looks at one draw only, so
it serves all numbers from 1 on. In the last path that fails the argument was never read. -/
theorem tags : (says (query 5) 400 true).reverse.map (call.plain.tags domain) = [[(0, [t])], [(1, [t, t])], [(2, [t, t, t])], [(3, [t, t, t, t])]] ∧
    (says (query 5) 400 false).reverse.map (call.plain.tags domain) =
      [[(0, [f])], [(1, [f, t]), (2, [f, t, none]), (3, [f, t, none, none])]] ∧
    (fails (query 5) 400).reverse.map (call.plain.tags domain) =
      [[(1, [none, f]), (2, [none, f, none]), (3, [none, f, none, none])], [(2, [t, t, f]), (3, [t, t, f, none])], [(3, [t, t, t, f])], []] := by
  decide +kernel

/-! ### Controls -/

/-- **A cut isn't a failure.** At fuel 1 the number 1 has 2 failures by its text. The program has found none, and all four assignments are
cut. Fuel 2 finds the failures, and still cuts the solution. -/
theorem cut_refused : (call.plain.dead 1).mass = 2 ∧ counts call.plain (query 1) [1] 400 = (0, 0, 0, 4, 0) ∧
    counts call.plain (query 2) [1] 400 = (0, 1, 2, 1, 0) ∧ counts call.plain (query 3) [1] 400 = (1, 1, 2, 0, 0) := by decide +kernel

/-- **A number that stands twice** counts once for each position. The path is found once, and it has one valuation. -/
theorem repeated : call.plain.massAll [1, 1, 2] (says (query 5) 400 true) = 3 ∧ call.plain.total [1, 1, 2] true = 3 ∧
    call.plain.massAll [1, 1, 2].eraseDups (says (query 5) 400 true) = 2 ∧
    (says (query 5) 400 true).reverse.map (call.plain.tags [1, 1, 2]) = [[], [(1, [t, t]), (1, [t, t])], [(2, [t, t, t])], []] := by
  decide +kernel

/-- **The text with one fuel for all matches counts wrong**: at fuel 2 it has found a solution that the program has cut. -/
theorem one_fuel_fails : counts call.plain ((⟨.old (recursion% callingDeep), 2, fun _ => .inr 1⟩ : Ask 1).ask unknown 2 Supply.root) [1] 400 =
    (1, 1, 2, 0, 0) ∧ counts call.plain (query 2) [1] 400 = (0, 1, 2, 1, 0) := by decide +kernel

/-! ## The 4 and the 15 -/

/-- **Step REP190's query is one of these**, with its older text. -/
theorem older (n : Nat) : (anyGated.L n Supply.root).toRef = (⟨.old gatedT, 1, fun _ => .inl true⟩ : Ask 1).ask unknown n Supply.root :=
  (anyGated_ask n).trans (Ask.old_ask gate unknown n Supply.root).symm

/-- How many draws of the whole list each path for `true` left open, as `2 ^ k`. -/
def padded (a : REP168.Ask 1) (t : REP157.Bit) : List Nat := (says t 400 true).reverse.map fun D =>
  2 ^ (REP179Client.every a domain).countP fun p => (bitOf D p).isNone

/-- **4 solutions and a padded count of 15**, for step REP190's query and for `anyDeep`. Each path counts once for its own number. If
it gets all draws of the list, the paths count for 8, 4, 2 and 1. That is what the naive world of step REP179 has. -/
theorem four_fifteen :
    (gate.massAll domain (says (anyGated.L 4 Supply.root).toRef 400 true), padded gate (anyGated.L 4 Supply.root).toRef,
      (REP179Client.foundNaive gate domain 1 400).1) = (4, [8, 4, 2, 1], 15) ∧
    (call.plain.massAll domain (says (query 5) 400 true), padded call.plain (query 5),
      (REP179Client.foundNaive call.plain domain 2 400).1) = (4, [8, 4, 2, 1], 15) := by decide +kernel

/-! ## Where the label condition enters -/

/-- **The number's own unknown as the bit.** The text knows nothing of it, and takes that bit for a draw of its own. -/
def clash : Ask 1 := ⟨deepT, 2, fun _ => .inr 0⟩

theorem clash_not_free (d : Nat) : ¬ Free clash.plain d := fun h => (free_iff _ d).mp h 0 (0 : Fin 2) rfl rfl

/-- **Then the counts are wrong**, though nothing is open: 3 assignments for `false` where the text has 2, and none for `true` where it
has 2. So neither bound of `answers_between` holds without the premise. -/
theorem clash_wrong : counts clash.plain (clash.ask unknown 5 Supply.root) [0, 1] 400 = (0, 3, 2, 0, 0) ∧
    clash.plain.total [0, 1] true = 2 ∧ clash.plain.total [0, 1] false = 2 := by decide +kernel

/-- **The step that breaks is `gives_with`**: for the number 0 and the bit `true` the assignment has 0 in the place of the bit. -/
theorem clash_step : ¬ ∀ x, clash.plain.gives 0 (clash.plain.with' 0 x) = clash.plain.at' 0 x := fun h =>
  nomatch h (.pair (.con (.there (.here .unit))) .unit)

/-- **The call may have the label 0 itself.** Step REP190's `Spare` forbids it, but its draws are all below that place. -/
def low : Ask 1 := ⟨.old gatedT, 0, fun _ => .inl true⟩

theorem low_right : ¬ low.plain.Spare ∧ (∀ d, Free low.plain d) ∧
    counts low.plain (low.ask unknown 4 Supply.root) domain 400 = (4, 0, 11, 0, 0) ∧ low.plain.total domain true = 4 :=
  ⟨fun h => Nat.lt_irrefl 0 h.1, fun d => (free_iff _ d).mpr fun _ _ h => (nomatch h), by decide +kernel, by decide +kernel⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP201.Kept.text' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.Kept.text
/-- info: 'Cleap.REP201.run_along' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.run_along
/-- info: 'Cleap.REP201.free_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.free_iff
/-- info: 'Cleap.REP201.gives_with' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.gives_with
/-- info: 'Cleap.REP201.sat_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.sat_iff
/-- info: 'Cleap.REP201.weight_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.weight_count
/-- info: 'Cleap.REP201.all_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.all_paths
/-- info: 'Cleap.REP201.answers_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.answers_between
/-- info: 'Cleap.REP201.failed_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.failed_between
/-- info: 'Cleap.REP201.total_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.total_exact
/-- info: 'Cleap.REP201.Ask.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.Ask.reads
/-- info: 'Cleap.REP201.Ask.cut_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.Ask.cut_none
/-- info: 'Cleap.REP201.Ask.old_ask' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP201.Ask.old_ask
/-- info: 'Cleap.Tests.REP201Client.anyDeep_ask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms anyDeep_ask
/-- info: 'Cleap.Tests.REP201Client.between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms between
/-- info: 'Cleap.Tests.REP201Client.failures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms failures
/-- info: 'Cleap.Tests.REP201Client.uncut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uncut
/-- info: 'Cleap.Tests.REP201Client.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact
/-- info: 'Cleap.Tests.REP201Client.sharp' depends on axioms: [propext] -/
#guard_msgs in #print axioms sharp
/-- info: 'Cleap.Tests.REP201Client.four_fifteen' depends on axioms: [propext] -/
#guard_msgs in #print axioms four_fifteen
/-- info: 'Cleap.Tests.REP201Client.clash_wrong' depends on axioms: [propext] -/
#guard_msgs in #print axioms clash_wrong
/-- info: 'Cleap.Tests.REP201Client.clash_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms clash_step
/-- info: 'Cleap.Tests.REP201Client.low_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms low_right

end Cleap.Tests.REP201Client
