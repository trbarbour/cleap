import Cleap.Bridge.REP76Agree
import Cleap.Bridge.REP96Exact
import Cleap.Tests.REP59Nested
import Cleap.Tests.REP96Queries

/-!
# Cleap.Tests.REP96Client: exact for the term, and exact for the query (step REP96)

doc/TASK-LEAN-AFTER-976.md, "REP96"; `Cleap/Bridge/REP96Exact.lean`; doc/reports/REPORT-REP96.md. The queries are in
`Cleap/Tests/REP96Queries.lean`, and this module imports them.

1. Five generated queries, and what the client says of each at fuel 0 and 1.
2. **The controls**: no fuel, a spent node budget, an unknown that nothing reads, a branch cut before the first answer, and an
   empty queue. Each premise of the third answer is needed.
3. The third answer after a cut: with a spent node budget, and with a cut match, below an empty type.
4. The condition is sufficient and not necessary.
-/

namespace Cleap.Tests.REP96Client

open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP69 (count)
open Cleap.REP76 (Follows ofTm ways nodes)
open Cleap.REP96
open Cleap.Tests.REP96Queries
open Cleap.REP41 (Ty)
open Cleap.REP51 (World valued bitTy)
open Cleap.REP59 (Typed)
open Cleap.Tests.REP59Nested
open Cleap.Tests.REP51Nested hiding Ref
open KicsLean (Program Refining searchAt)

/-! ## The queries -/

abbrev coinsS := ofTm (source% coins)
abbrev knownS := ofTm (source% known)
abbrev idleS := ofTm (source% idle)
abbrev firstS := ofTm (source% cutFirst)
abbrev failsS := ofTm (source% cutFails)

theorem coins_follows : Follows coins.L coinsS := agreement% coins
theorem known_follows : Follows known.L knownS := agreement% known
theorem idle_follows : Follows idle.L idleS := agreement% idle
theorem first_follows : Follows cutFirst.L firstS := agreement% cutFirst
theorem fails_follows : Follows cutFails.L failsS := agreement% cutFails

/-- What the client says: the answer, and the counts of `true` and `false`. -/
def said {term text : Bool → Nat} (j : Judged term text) : Known × Nat × Nat := (j.known, j.low true, j.low false)

/-- The raw reply: whether the client of step REP69 says `exact`, the cut match, and the spent budget. -/
def raw (W : World) (q : Program Ref) (n budget : Nat) : Bool × Bool × Bool :=
  let c := count W bit q n budget
  (c.exact, c.reply.flags.narrowingCut, c.reply.flags.budgetCut)

/-! ## The controls -/

/-- **No fuel.** The client of step REP69 says exact, for 0 and 0, although the text has 1 and 1. The judgement says that this is
the term. With one unit of fuel it is the text. -/
theorem no_fuel : raw (worldOf knownS) (refer known.L) 0 3 = (true, true, false) ∧
    said (judgeQuery known_follows rfl 0 3) = (.explored, 0, 0) ∧
    said (judgeQuery known_follows rfl 1 3) = (.justified, 1, 1) ∧ (ways knownS true, ways knownS false) = (1, 1) := by
  decide +kernel

/-- **Fuel 0 isn't always too little**: a match on a coin needs none. -/
theorem coins_only : said (judgeQuery coins_follows rfl 0 7) = (.justified, 3, 1) ∧
    (ways coinsS true, ways coinsS false) = (3, 1) := by decide +kernel

/-- **A spent node budget.** One node before the end two assignments of eight are still open. No match was cut, so that flag alone
says nothing. -/
theorem short_budget : raw (worldOf firstS) (refer cutFirst.L) 1 6 = (false, false, true) ∧
    said (judgeQuery first_follows rfl 1 6) = (.bounds, 4, 2) ∧
    said (judgeQuery first_follows rfl 1 7) = (.justified, 6, 2) := by
  decide +kernel

/-- **An unknown that nothing reads** is in the text, so it is in the world, and each answer counts twice. The search never sees
it. -/
theorem idle_unknown : said (judgeQuery idle_follows rfl 0 3) = (.justified, 2, 2) ∧
    (ways idleS true, ways idleS false) = (2, 2) ∧ (worldOf idleS).length = 2 := by decide +kernel

/-- **A branch cut before the first answer.** After four nodes the cut is there and no answer. Then two answers come, for 2
assignments each, exactly so in the term. The text has 6 and 2. -/
theorem cut_first : raw (worldOf firstS) (refer cutFirst.L) 0 4 = (false, true, true) ∧
    said (judgeQuery first_follows rfl 0 4) = (.bounds, 0, 0) ∧
    raw (worldOf firstS) (refer cutFirst.L) 0 7 = (true, true, false) ∧
    said (judgeQuery first_follows rfl 0 7) = (.explored, 2, 2) ∧ (ways firstS true, ways firstS false) = (6, 2) := by
  decide +kernel

/-- **An empty queue isn't completeness.** The runtime's search has ended here, with nodes to spare, no path waits, and there is no
answer at all. The text has two. -/
theorem empty_queue : (searchAt (refer known.L) 0 60).answers.length = 0 ∧ (searchAt (refer known.L) 0 60).nodes = 3 ∧
    (searchAt (refer known.L) 0 60).flags.budgetCut = false ∧ (searchAt (refer known.L) 0 60).flags.narrowingCut = true ∧
    ways knownS true + ways knownS false = 2 := by decide +kernel

/-- **By the theorem**, at every positive fuel and budget from the bound of the text on, with no run. -/
theorem always (n : Nat) {budget : Nat} (hb : 15 ≤ budget) (v : Bool) :
    (judgeQuery first_follows rfl (n + 1) budget).low v = if v then 6 else 2 :=
  (Judged.low_justified _ (judgeQuery_justified first_follows rfl n hb) v).trans (by revert v; decide)

/-! ## The third answer after a cut -/

/-- A program that doesn't depend on fuel. -/
def fixed (t : Ref) : Refining Ref := ⟨run t, fun _ _ => KicsLean.Bool.L.Approx.refl t⟩

theorem hollow_setting : Setting hollow bit (fixed isNone) (valued hollow isNone) :=
  ⟨fun _ => hollow_typed, fun _ b => Cleap.REP31.reads_of_settled isNone_settled b, fun n => ⟨n, Nat.le_refl n, fun _ => rfl⟩⟩

/-- **The node budget was spent, a path waits, and the count is justified**: the path says `some _`, which has no value. -/
theorem spent_and_right : raw hollow (run isNone) 0 2 = (true, false, true) ∧
    said (judge hollow_setting 0 2) = (.justified, 1, 0) := by decide +kernel

/-- `bad (e : Empty) | ok`. -/
def vacant : World := [([0], .data (.alt (.field empty .nil) (.alt .nil .none)))]
/-- `match x with | bad _ => .. | ok => true`, where the first branch needs fuel. -/
def late (n : Nat) : Ref := .choice x [1, 0] fun | 0 => (match n with | 0 => .cut | _ + 1 => .false) | 1 => .true | _ => .fail

theorem late_typed (n : Nat) : Typed vacant (late n) := by
  refine .of_within (by decide) (.choice (cs := .alt (.field empty .nil) (.alt .nil .none)) rfl ?_ ?_) (.choice trivial ?_)
  · intro k a h
    match k with
    | 0 | 1 => cases h; rfl
    | _ + 2 => cases h
  · intro k a h
    match k, n with
    | 0, 0 => exact .cut
    | 0, _ + 1 => exact .false
    | 1, _ => exact .true
    | _ + 2, _ => cases h
  · intro k a h
    match k, n with
    | 0, 0 => exact .cut
    | 0, _ + 1 => exact .false
    | 1, _ => exact .true
    | _ + 2, _ => cases h

def lateP : Refining Ref where
  run n _ := late n
  refines {n m} _ h := .choice fun
    | 0 => match n, m, h with
      | 0, _, _ => .cut _
      | _ + 1, _ + 1, _ => .false
    | 1 => .true
    | _ + 2 => .fail

theorem late_setting : Setting vacant bit lateP (fun v => if v then 1 else 0) where
  typed := late_typed
  reads n b := by
    refine Cleap.REP31.reads_of_settled (.choice fun k => ?_) b
    match k, n with
    | 0, 0 => exact .cut
    | 0, _ + 1 => exact .false
    | 1, _ => exact .true
    | _ + 2, _ => exact .fail
  reached n := ⟨n + 1, Nat.le_succ n, (by decide +kernel : ∀ v, valued vacant (late 1) v = if v then 1 else 0)⟩

/-- **A match was cut first, and the count is justified all the same**: `ok` is the only value, and it is counted. The sufficient
condition fails here, and the sum of the counts decides. -/
theorem cut_and_right : raw vacant lateP.run 0 3 = (true, true, false) ∧ said (judge late_setting 0 3) = (.justified, 1, 0) := by
  decide +kernel

/-! ## Not a necessary condition -/

/-- What the reply shows at fuel 0: the answers with their paths, the nodes and the flags. -/
def seen (o : Option (Raw 0)) (q : Program _root_.Bool.L) : List (Bool × KicsLean.DecisionMap) × Nat × KicsLean.Flags :=
  let c := (count (worldOf o) bit (refer q) 0 7).reply
  (c.answers.map fun a => (bit a, a.map), c.nodes, c.flags)

/-- **The client can be right and not know it.** The cut match can only fail, so 2 and 2 are the counts of the text too. The raw
reply is the same as for `cutFirst`, where they are wrong. So no rule that reads only the reply and the world can do better. -/
theorem right_unknown : said (judgeQuery fails_follows rfl 0 7) = (.explored, 2, 2) ∧
    (ways failsS true, ways failsS false) = (2, 2) ∧ said (judgeQuery first_follows rfl 0 7) = (.explored, 2, 2) ∧
    worldOf failsS = worldOf firstS ∧ seen failsS cutFails.L = seen firstS cutFirst.L := by decide +kernel

/--
info: 'Cleap.REP96.judge' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms judge
/--
info: 'Cleap.REP96.judgeQuery_justified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms judgeQuery_justified

end Cleap.Tests.REP96Client
