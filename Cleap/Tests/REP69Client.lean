import Cleap.Bridge.REP69Stop
import Cleap.Tests.REP59Nested

/-!
# Cleap.Tests.REP69Client: a count that stops when nothing is left to count (step REP69)

doc/TASK-LEAN-AFTER-811.md, "REP69"; `Cleap/Bridge/REP69Stop.lean`; doc/reports/REPORT-REP69.md. The types and most queries are
those of steps REP51 and REP59. `hollow` has one unknown of the type `none | some (e : Empty)`.

1. An empty type: the client stops, its count is right for every budget, and the raw flag still says that paths wait.
2. A sibling that has values: one path without values is no reason to stop.
3. A client that wants the answers: what it misses if it stops too.
4. The cost of the weights, with and without a gain.
5. Another fuel, and worlds with an entry left out.
-/

namespace Cleap.Tests.REP69Client

open Cleap.REP24 (occurrences round Reads searchAt_round)
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP41 (Ty)
open Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.Tests.REP51Nested Cleap.Tests.REP59Nested
open KicsLean (searchAt Program DecisionMap)

/-- What the client says: the counts of `true` and `false`, whether they are exact, the visited nodes, and the raw flag. -/
def said (W : World) (P : Program Ref) (n budget : Nat) : (Nat × Nat) × Bool × Nat × Bool :=
  let k := count W bit P n budget
  ((k.low true, k.low false), k.exact, k.reply.nodes, k.reply.flags.budgetCut)

/-- The cost: the nodes, the weighed paths, and the looks into them. -/
def cost (W : World) (P : Program Ref) (budget : Nat) : Nat × Nat × Nat :=
  let k := count W bit P 0 budget
  (k.reply.nodes, k.sizes, k.looks)

theorem reads {t : Ref} (h : Settled t) (n budget : Nat) : Reads bit (searchAt (run t) n budget).answers := by
  rw [(searchAt_round _ n budget).1]
  exact fun a ha => reads_of_settled h budget a (List.mem_reverse.mp ha)

/-! ## An empty type -/

/-- **It stops after two nodes**, whatever the budget. The path `some _` still waits, so the raw flag is set. -/
theorem hollow_rows : [0, 1, 2, 3, 60].map (said hollow (run isNone) 0) =
    [((0, 0), false, 0, true), ((0, 0), false, 1, true), ((1, 0), true, 2, true), ((1, 0), true, 2, true),
      ((1, 0), true, 2, true)] := by decide +kernel

/-- **By the theorems**: from two nodes on the client returns one result, and its count is that of the assignments and that of the
runtime at every budget. -/
theorem hollow_exact (budget : Nat) (h : 2 ≤ budget) (v : Bool) :
    count hollow bit (run isNone) 0 budget = count hollow bit (run isNone) 0 2 ∧
    (count hollow bit (run isNone) 0 budget).low v = valued hollow isNone v ∧
    shares hollow (occurrences bit v (searchAt (run isNone) 0 budget).answers) = valued hollow isNone v := by
  have e : (count hollow bit (run isNone) 0 2).exact = true := by decide +kernel
  have hc := count_exact (P := run isNone) (n := 0) hollow_typed e (reads isNone_settled 0 _) v
  have hm := count_more hollow bit (run isNone) 0 2 e h
  rw [hm]
  exact ⟨rfl, hc.1, (hc.2 budget (Nat.le_trans (count_reply ..).2 h)).trans hc.1⟩

/-- **The gain**, when a search waits below the empty type: 2 nodes instead of 7, and the right count, 6. -/
theorem below_rows : said [([0], opt empty), ([1], outer)] (run below) 0 60 = ((6, 0), true, 2, true) ∧
    (searchAt (run below) 0 60).nodes = 7 ∧ valued [([0], opt empty), ([1], outer)] below true = 6 := by decide +kernel

/-! ## A sibling with values -/

/-- `none | bad (e : Empty) | good (b : Bool)`. -/
def three : Ty .type := .data (.alt .nil (.alt (.field empty .nil) (.alt (.field bitTy .nil) .none)))
def mixed : World := [([0], three)]
/-- `match x with | none => true | bad _ => false | good b => b`. -/
def sibling : Ref := .choice x [0, 1, 1] fun | 0 => .true | 1 => .false | 2 => caseBit c .false .true | _ => .fail

theorem sibling_typed : Typed mixed sibling := by
  refine .of_within (by decide) (.choice (cs := .alt .nil (.alt (.field empty .nil) (.alt (.field bitTy .nil) .none))) rfl ?_ ?_)
    (.choice trivial ?_)
  · intro k a h
    match k with
    | 0 | 1 | 2 => cases h; rfl
    | _ + 3 => cases h
  · intro k a h
    match k with
    | 0 => exact .true
    | 1 => exact .false
    | 2 => cases h; exact case_within (cs := .alt .nil (.alt .nil .none)) rfl ⟨rfl, rfl⟩ .false .true
    | _ + 3 => cases h
  · intro k a h
    match k with
    | 0 => exact .true
    | 1 => exact .false
    | 2 => cases h; exact case_good c_scope .false .true
    | _ + 3 => cases h

/-- **One path without values isn't enough.** After two nodes the next path is `bad _`, of weight 0, and behind it waits `good _`,
of weight 2. The client goes on to the end: 2 and 1. A client that stopped at the first path of weight 0 would say 1 and 0. -/
theorem sibling_rows : (round sibling 2).2.map (size mixed) = [0, 2] ∧ said mixed (run sibling) 0 2 = ((1, 0), false, 2, true) ∧
    said mixed (run sibling) 0 60 = ((2, 1), true, 6, false) ∧
    (valued mixed sibling true, valued mixed sibling false) = (2, 1) := by decide +kernel

/-- **By the theorem**: whatever the budget, if the client says `exact` then its count is right. -/
theorem sibling_exact (budget : Nat) (h : (count mixed bit (run sibling) 0 budget).exact = true) (v : Bool) :
    (count mixed bit (run sibling) 0 budget).low v = valued mixed sibling v := by
  refine (count_exact (P := run sibling) (n := 0) sibling_typed h (reads ?_ 0 _) v).1
  exact .choice fun
    | 0 => .true
    | 1 => .false
    | 2 => settled_case .false .true fun _ => .fail
    | _ + 3 => .fail

/-! ## A client that wants the answers -/

/-- **The runtime finds a second answer**, `false` on the path `some _`. It stands for no value, so the count doesn't miss it.
The list of answers does, and the raw flag of the client's reply says so. For `below` three answers are missing. -/
theorem answers_missing :
    ((count hollow bit (run isNone) 0 60).reply.answers.map bit, (searchAt (run isNone) 0 60).answers.map bit) =
      ([true], [true, false]) ∧
    (searchAt (run isNone) 0 60).answers.map (fun a => size hollow a.map) = [1, 0] ∧
    (count hollow bit (run isNone) 0 60).reply.flags.budgetCut = true ∧
    ((count [([0], opt empty), ([1], outer)] bit (run below) 0 60).reply.answers.length,
      (searchAt (run below) 0 60).answers.length) = (1, 4) := by decide +kernel

/-- **By the theorem**, a later answer that has an assignment has it from an answer that is there already, with the same value. -/
theorem hollow_covered (budget : Nat) {a : KicsLean.Answer Ref} (ha : a ∈ (searchAt (run isNone) 0 budget).answers)
    {v : Cleap.REP41.Val (record hollow)} (hv : v ∈ Cleap.REP41.all (record hollow))
    (hs : KicsLean.satB (Cleap.REP37.val (assign v)) a.map = true) :
    ∃ a' ∈ (count hollow bit (run isNone) 0 2).reply.answers, KicsLean.satB (Cleap.REP37.val (assign v)) a'.map = true ∧
      bit a' = bit a :=
  nothing_new (P := run isNone) (n := 0) (budget := 2) hollow_typed (by decide +kernel)
    (reads isNone_settled 0 _) (reads isNone_settled 0 _) ha hv hs

/-! ## The cost -/

/-- The paths that a client would weigh if it weighed the whole queue before each node. -/
def again (t : Ref) (nodes : Nat) : Nat := ((List.range (nodes + 1)).map fun k => (round t k).2.length).sum

/-- Nodes, weighed paths, looks. **With a gain**: 3 weighings with 7 looks save 5 of 7 nodes. **Without**: 5 weighings with 10
looks save nothing. Weighing the whole queue each time would take 10 weighings for `sibling` instead of 6. -/
theorem costs : cost [([0], opt empty), ([1], outer)] (run below) 60 = (2, 3, 7) ∧ cost one (run innerT) 60 = (5, 5, 10) ∧
    cost mixed (run sibling) 60 = (6, 6, 10) ∧ again sibling 6 = 10 := by decide +kernel

/-- **An unknown that the query doesn't ask for costs a look in each weighing**: here 15 looks instead of 10. -/
theorem idle_cost : cost (one ++ [([1], two)]) (run innerT) 60 = (5, 5, 15) := by decide +kernel

/-- **Where all types have values the client is the runtime**, by the theorem: the same reply at every budget. -/
theorem no_gain (budget : Nat) : (count one bit (run innerT) 0 budget).reply = searchAt (run innerT) 0 budget :=
  count_full (by decide) bit (run innerT) 0 budget

/-! ## Another fuel -/

/-- **`exact` is about one fuel.** At fuel 0 the count is 1 and exact, and at fuel 1 it is 5 and 1. At fuel 0 the raw flag for
fuel is set, and the client hands it on. -/
theorem fuels : said one fueled 0 60 = ((1, 0), true, 3, false) ∧ said one fueled 1 60 = ((5, 1), true, 5, false) ∧
    (count one bit fueled 0 60).reply.flags.narrowingCut = true ∧
    (count one bit fueled 1 60).reply.flags.narrowingCut = false := by decide +kernel

/-! ## An entry left out of the world -/

/-- **Without the entry of `y`** the client stops at the same node, says `exact`, and gives 1 instead of 6. -/
theorem without_y : said [([0], opt empty)] (run below) 0 60 = ((1, 0), true, 2, true) ∧
    said [([0], opt empty), ([1], outer)] (run below) 0 60 = ((6, 0), true, 2, true) := by decide +kernel

/-- The premise `Typed` fails: a path of the query asks for `y`. -/
theorem without_y_untyped : ¬ Typed [([0], opt empty)] below := fun h =>
  absurd (h.linked 2 [(y, .ctor 0 0), (x, .ctor 1 1)] (by decide +kernel)) (by decide)

/-- **But a check of the paths that were seen can't find it.** Each path that the client weighed fits the short world, because it
stops before the query asks for `y`. -/
theorem without_y_unseen : ∀ k, k ≤ 2 → ∀ D ∈ (round below k).2, Linked [([0], opt empty)] D := by
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ => decide +kernel

/-- **Without the entry of `x`**, whose type has the empty one inside, there is no gain, and the count is 11 and 1. -/
theorem without_x : said [([1], outer)] (run below) 0 60 = ((11, 1), true, 7, false) := by decide +kernel

/-- **An unknown of an empty type that the query never asks for.** With its entry no assignment exists and the client stops at
once. Without it the client counts 5 and 1. Then `Typed` holds, for the smaller world, and the count is right for that one. So no
premise about the query can find the omission. -/
theorem without_idle : said [([0], outer), ([1], empty)] (run innerT) 0 60 = ((0, 0), true, 0, true) ∧
    said one (run innerT) 0 60 = ((5, 1), true, 5, false) ∧ Typed one innerT := ⟨by decide +kernel, by decide +kernel, typed.1⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP69.looks_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms looks_world
/-- info: 'Cleap.REP69.start_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms start_ok
/-- info: 'Cleap.REP69.move_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms move_ok
/-- info: 'Cleap.REP69.go_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms go_follows
/-- info: 'Cleap.REP69.go_more' does not depend on any axioms -/
#guard_msgs in #print axioms go_more
/-- info: 'Cleap.REP69.count_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_spec
/-- info: 'Cleap.REP69.count_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_reply
/-- info: 'Cleap.REP69.count_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_first
/-- info: 'Cleap.REP69.count_sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_sizes
/-- info: 'Cleap.REP69.count_looks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_looks
/-- info: 'Cleap.REP69.count_more' depends on axioms: [propext] -/
#guard_msgs in #print axioms count_more
/-- info: 'Cleap.REP69.count_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_exact
/-- info: 'Cleap.REP69.nothing_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nothing_new
/-- info: 'Cleap.REP69.count_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_full
/-- info: 'Cleap.Tests.REP69Client.hollow_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hollow_exact
/-- info: 'Cleap.Tests.REP69Client.sibling_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sibling_exact
/-- info: 'Cleap.Tests.REP69Client.hollow_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hollow_covered
/-- info: 'Cleap.Tests.REP69Client.no_gain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_gain
/-- info: 'Cleap.Tests.REP69Client.without_y_untyped' depends on axioms: [propext] -/
#guard_msgs in #print axioms without_y_untyped

end Cleap.Tests.REP69Client
