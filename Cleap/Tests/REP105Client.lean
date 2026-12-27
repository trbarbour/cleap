import Cleap.Bridge.REP105Same
import Cleap.Tests.REP96Client
import Cleap.Tests.REP105Queries

/-!
# Cleap.Tests.REP105Client: three texts, one search (step REP105)

doc/TASK-LEAN-AFTER-1017.md, "REP105"; `Cleap/Bridge/REP105Same.lean`; doc/reports/REPORT-REP105.md. Two of the queries are
those of step REP96, the third is in `Cleap/Tests/REP105Queries.lean`.

1. At fuel 0 the generator's programs are the same term. So a client sees the same, whatever it looks at.
2. The counts of the texts differ. So no rule and no function of what is seen can be right for all three.
3. What is hidden: the two branches of the match that was cut. They are seen at fuel 1.
4. The text tells the three apart. The world alone, the flags and a larger budget don't.
-/

namespace Cleap.Tests.REP105Client

open Cleap.REP31 (bit)
open Cleap.REP69 (Count)
open Cleap.REP76 (Follows ofTm ways)
open Cleap.REP96 Cleap.REP105
open Cleap.Tests.REP96Queries Cleap.Tests.REP105Queries
open Cleap.Tests.REP96Client (firstS failsS first_follows fails_follows)
open KicsLean (Normalize Probe Supply ID DecisionMap searchAt)

abbrev falseS := ofTm (source% cutFalse)

/-- The branch behind the cut match gives `true`, nothing, or `false`. -/
def first : Query := ⟨cutFirst.L, firstS, first_follows, rfl⟩
def fails : Query := ⟨cutFails.L, failsS, fails_follows, rfl⟩
def falses : Query := ⟨cutFalse.L, falseS, agreement% cutFalse, rfl⟩

/-! ## The same search -/

theorem choices {i : ID} {ars : List Nat} {f g : Nat → _root_.Bool.L} (h : ∀ k, f k = g k) :
    _root_.Bool.L.choice i ars f = .choice i ars g := congrArg _ (funext h)

/-- **At fuel 0 the three programs are the same term**, at every place, and their worlds are the same. -/
theorem same : first.seen 0 = fails.seen 0 ∧ first.seen 0 = falses.seen 0 := by
  refine ⟨look (by decide) fun s => ?_, look (by decide) fun s => ?_⟩ <;>
  exact choices fun
    | 0 | 1 => choices fun
      | 0 | 1 | _ + 2 => rfl
    | _ + 2 => rfl

/-- **So nothing in the client's answer differs**, at any budget: counts, waiting assignments, weighings, looks, flags, nodes,
values and paths. Nor in the runtime's own reply. -/
theorem same_answers (budget : Nat) : first.count 0 budget = fails.count 0 budget ∧ first.count 0 budget = falses.count 0 budget ∧
    searchAt first.run 0 budget = searchAt fails.run 0 budget ∧ searchAt first.run 0 budget = searchAt falses.run 0 budget := by
  simp only [client_seen, reply_seen, ← same.1, ← same.2, and_self]

/-- What a client sees at fuel 0: 2 and 2, exact, nothing waits, one cut match, 7 nodes, two answers. -/
theorem shown : let c := first.count 0 60
    ((c.low true, c.low false), c.exact, c.wait, c.reply.flags.narrowingCut, c.reply.flags.budgetCut, c.reply.nodes) =
      ((2, 2), true, 0, true, false, 7) ∧ c.reply.answers.map bit = [false, true] := by decide +kernel

/-! ## Different texts -/

/-- **The counts of the texts**, of `true` and of `false`. The client is right about `fails` only. -/
theorem counts : [first, fails, falses].map (fun Q => (ways Q.text true, ways Q.text false)) = [(6, 2), (2, 2), (2, 6)] ∧
    [first, fails, falses].map (fun Q => decide (Q.Right 0 60)) = [false, true, false] ∧
    [first, fails, falses].map (fun Q => decide (Q.Right 1 60)) = [true, true, true] := by decide +kernel

/-- From 7 nodes on the count at fuel 0 is the same. -/
theorem settled {budget : Nat} (hb : 7 ≤ budget) (Q : Query) (hQ : (Q.count 0 7).exact = true) : Q.count 0 budget = Q.count 0 7 :=
  Cleap.REP69.count_more _ _ _ _ _ hQ hb

/-- **No predicate on anything that is seen at fuel 0 says when the count is right**, for every budget that ends the search. -/
theorem undecided {budget : Nat} (hb : 7 ≤ budget) {α : Type} (f : Seen → α) :
    ¬ ∃ d : α → Prop, ∀ Q : Query, d (f (Q.seen 0)) ↔ Q.Right 0 budget := by
  refine no_rule (P := fails) (Q := first) same.1.symm ?_ ?_ f <;> unfold Query.Right
  · rw [settled hb fails (by decide +kernel)]; decide +kernel
  · rw [settled hb first (by decide +kernel)]; decide +kernel

/-- **In particular for the client's own answers at all budgets together**, with the world. -/
theorem undecided_client {budget : Nat} (hb : 7 ≤ budget) : ¬ ∃ d : Cleap.REP51.World × (Nat → Count) → Prop,
    ∀ Q : Query, d (worldOf Q.text, fun b => Q.count 0 b) ↔ Q.Right 0 budget :=
  undecided hb fun s => (s.world, fun b => Cleap.REP69.count s.world bit (fun _ p => (s.term p).toRef) 0 b)

/-- **No function of it gives the counts**, of either value. -/
theorem uncounted {α : Type} (f : Seen → α) (v : Bool) :
    ¬ ∃ g : α → Bool → Nat, ∀ Q : Query, g (f (Q.seen 0)) v = ways Q.text v := by
  cases v
  · exact no_counts same.2 (by decide) f
  · exact no_counts same.1 (by decide) f

/-- **Bounds that are always right are at least from 2 to 6 here**, for both values. -/
theorem widest (b : Seen → Bool → Cleap.REP50.Between)
    (hb : ∀ (Q : Query) (v : Bool), (b (Q.seen 0) v).low ≤ ways Q.text v ∧ ways Q.text v ≤ (b (Q.seen 0) v).high) (v : Bool) :
    (b (first.seen 0) v).low ≤ 2 ∧ 6 ≤ (b (first.seen 0) v).high := by
  cases v
  · have h := both_inside same.2 b hb false
    exact ⟨Nat.le_trans h.1 (by decide), Nat.le_trans (by decide) h.2⟩
  · have h := both_inside same.1 b hb true
    exact ⟨Nat.le_trans h.1 (by decide), Nat.le_trans (by decide) h.2⟩

/-! ## What is hidden -/

/-- What a path meets in the term: a value, a failure, a cut, or a question. -/
inductive Met
  | value (b : Option Bool) | fail | cut | more
  deriving DecidableEq

def met (Q : Query) (n : Nat) (D : DecisionMap) : Met :=
  match Normalize.probe D (refer Q.run n Supply.root) with
  | .value .true => .value (some true)
  | .value .false => .value (some false)
  | .value _ => .value none
  | .fail => .fail
  | .cut => .cut
  | .need .. | .assume .. => .more

/-- The two paths through the match on `x`, and the two through the match on `d`. -/
def below : List DecisionMap := [0, 1].map fun k => [(.prog [2], .ctor k 0), (.prog [0], .ctor 0 0)]
def beside : List DecisionMap := [0, 1].map fun k => [(.prog [1], .ctor k 0), (.prog [0], .ctor 1 0)]

/-- **The hidden observation is what the two branches of the match on `x` give.** At fuel 0 both are a cut. At fuel 1 they give
`true`, nothing and `false`, and all else is as before. -/
theorem hidden : [first, fails, falses].map (fun Q => below.map (met Q 0)) = [[.cut, .cut], [.cut, .cut], [.cut, .cut]] ∧
    [first, fails, falses].map (fun Q => below.map (met Q 1)) =
      [[.value (some true), .value (some true)], [.fail, .fail], [.value (some false), .value (some false)]] ∧
    ∀ Q ∈ [first, fails, falses], beside.map (met Q 0) = [.value (some false), .value (some true)] ∧
      beside.map (met Q 1) = [.value (some false), .value (some true)] := by decide +kernel

/-! ## What tells them apart -/

/-- **The text**: with it the same answer of the client is refused for two queries and accepted for one. -/
theorem text_decides : [first, fails, falses].map (fun Q => Check Q.text (first.count 0 60)) = [false, true, false] := by
  decide +kernel

/-- **One unit of fuel** tells them apart too, by the theorem: queries that look the same at fuel 1 have the same counts. -/
theorem fuel_tells : first.seen 1 ≠ fails.seen 1 ∧ first.seen 1 ≠ falses.seen 1 :=
  ⟨fun h => absurd (seen_ways h true) (by decide), fun h => absurd (seen_ways h true) (by decide)⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP105.exact_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact_right
/-- info: 'Cleap.REP105.seen_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seen_ways
/-- info: 'Cleap.Tests.REP105Client.undecided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms undecided
/-- info: 'Cleap.Tests.REP105Client.uncounted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uncounted

end Cleap.Tests.REP105Client
