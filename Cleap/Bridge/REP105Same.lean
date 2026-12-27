import Cleap.Bridge.REP96Exact

/-!
# Cleap.Bridge.REP105Same: what no client can tell from a search without fuel (step REP105, an experiment)

doc/TASK-LEAN-AFTER-1017.md, "REP105"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP105.md. Step REP96 gives a
condition under which a count is that of the text. It isn't necessary, and here is why no client can have one that is, at fuel 0.

* `Query`: a generated query of step REP76's fragment, with its text, its agreement proof and the check that its result is read.
* `Seen`: the most that a client can see at one fuel: the typed world, and the **whole term** that the generator's program gives
  at each place. `client_seen` and `reply_seen`: the counts, flags, nodes and costs of step REP69's client at every budget, and
  the runtime's own reply with its values and paths, are functions of it.
* **`no_rule`**: if two queries look the same, and the count is right for one and wrong for the other, then no predicate on what
  is seen says when the count is right. **`no_counts`**: nor does a function of it give the right counts. `both_inside`: bounds
  that are always right contain the counts of both.
* `exact_right`: at a positive fuel the flag `exact` is enough. `seen_ways`: queries that look the same there have the
  same counts. So such a pair exists at fuel 0 only.
* `Check`: the count and the text together decide.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP105

open KicsLean Cleap.REP59 Cleap.REP69 Cleap.REP76 Cleap.REP96
open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)

/-- **A generated query** with everything that step REP96 asks for. -/
structure Query where
  run : Program _root_.Bool.L
  text : Option (Raw 0)
  follows : Follows run text
  read : reads text = true

/-! ## What can be seen -/

/-- **All that a run at one fuel can depend on.** A search doesn't show the term itself, so this is more than any client has. -/
structure Seen where
  world : REP51.World
  term : Supply → _root_.Bool.L

def Query.seen (Q : Query) (n : Nat) : Seen := ⟨worldOf Q.text, Q.run n⟩

/-- Two queries look the same if they have the same world and the same term at each place. -/
theorem look {P Q : Query} {n : Nat} (hw : worldOf P.text = worldOf Q.text) (h : ∀ s, P.run n s = Q.run n s) :
    P.seen n = Q.seen n := by
  unfold Query.seen; rw [hw, funext h]

/-- The client of step REP69 for a query. -/
def Query.count (Q : Query) (n budget : Nat) : Count := REP69.count (worldOf Q.text) bit (refer Q.run) n budget

/-- **The whole answer of the client is a function of what is seen**, at every budget. -/
theorem client_seen (Q : Query) (n budget : Nat) :
    Q.count n budget = REP69.count (Q.seen n).world bit (fun _ s => ((Q.seen n).term s).toRef) 0 budget := rfl

/-- **So is the runtime's own reply**: values, paths, flags and nodes. -/
theorem reply_seen (Q : Query) (n budget : Nat) :
    searchAt Q.run n budget = searchAt (fun _ s => (Q.seen n).term s) 0 budget := rfl

/-! ## No rule -/

/-- The count is that of the text, for both values. -/
def Query.Right (Q : Query) (n budget : Nat) : Prop := ∀ v, (Q.count n budget).low v = ways Q.text v

instance (Q : Query) (n budget : Nat) : Decidable (Q.Right n budget) := inferInstanceAs (Decidable (∀ _, _))

/-- **No predicate on what is seen says when the count is right**, if two queries look the same and the count is right for
only one of them. `f` is any part of what is seen, and the predicate needn't be computable. -/
theorem no_rule {P Q : Query} {n budget : Nat} (hs : P.seen n = Q.seen n) (hP : P.Right n budget) (hQ : ¬ Q.Right n budget)
    {α : Type} (f : Seen → α) : ¬ ∃ d : α → Prop, ∀ R : Query, d (f (R.seen n)) ↔ R.Right n budget :=
  fun ⟨_, h⟩ => hQ ((h Q).mp (hs ▸ (h P).mpr hP))

/-- **No function of what is seen gives the counts of the text**, if two queries look the same and their texts have different
counts. -/
theorem no_counts {P Q : Query} {n : Nat} (hs : P.seen n = Q.seen n) {v : Bool} (h : ways P.text v ≠ ways Q.text v)
    {α : Type} (f : Seen → α) : ¬ ∃ g : α → Bool → Nat, ∀ R : Query, g (f (R.seen n)) v = ways R.text v :=
  fun ⟨g, hg⟩ => h ((hg P).symm.trans (Eq.trans (congrArg (fun s => g (f s) v) hs) (hg Q)))

/-- **Bounds that are right for every query** contain the counts of all queries that look the same. -/
theorem both_inside {P Q : Query} {n : Nat} (hs : P.seen n = Q.seen n) (b : Seen → Bool → REP50.Between)
    (hb : ∀ (R : Query) (v : Bool), (b (R.seen n) v).low ≤ ways R.text v ∧ ways R.text v ≤ (b (R.seen n) v).high) (v : Bool) :
    (b (P.seen n) v).low ≤ min (ways P.text v) (ways Q.text v) ∧
      max (ways P.text v) (ways Q.text v) ≤ (b (P.seen n) v).high := by
  have h₁ := hb P v
  have h₂ := hb Q v
  rw [← hs] at h₂
  exact ⟨Nat.le_min.mpr ⟨h₁.1, h₂.1⟩, Nat.max_le.mpr ⟨h₁.2, h₂.2⟩⟩

/-! ## With fuel, and with the text -/

/-- The judgement of step REP96 has the numbers of the client. -/
theorem judge_low (Q : Query) (n budget : Nat) : (judgeQuery Q.follows Q.read n budget).low = (Q.count n budget).low := by
  unfold judgeQuery judge
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- **At every positive fuel an exact count is right.** -/
theorem exact_right (Q : Query) {n budget : Nat} (h : (Q.count (n + 1) budget).exact = true) : Q.Right (n + 1) budget := by
  intro v
  obtain ⟨r, e, hr⟩ := Q.follows
  have hc : (Q.count (n + 1) budget).reply.flags.narrowingCut = false := by
    show (REP69.count _ _ _ _ _).reply.flags.narrowingCut = false
    rw [(count_reply ..).1]
    refine Whole.search ?_ _
    show Whole (Q.run (n + 1) Supply.root).toRef
    rw [show (Q.run (n + 1) Supply.root).toRef = _ from hr (n + 1) Supply.root, Raw.trans_eq]
    exact lift_whole _ n _ fun x => x.elim0
  exact (congrFun (judge_low Q (n + 1) budget) v).symm.trans
    (Judged.low_justified _ (judge_justified (setting Q.follows Q.read) h hc) v)

/-- **At every positive fuel queries that look the same have the same counts.** So fuel 0 is the only fuel for such a pair. -/
theorem seen_ways {P Q : Query} {n : Nat} (hs : P.seen (n + 1) = Q.seen (n + 1)) (v : Bool) : ways P.text v = ways Q.text v := by
  have right : ∀ R : Query, nodes R.text ≤ max (nodes P.text) (nodes Q.text) →
      (R.count (n + 1) (max (nodes P.text) (nodes Q.text))).low v = ways R.text v := fun R hb =>
    (congrFun (judge_low R _ _) v).symm.trans (Judged.low_justified _ (judgeQuery_justified R.follows R.read n hb) v)
  have h := right P (Nat.le_max_left _ _)
  rw [client_seen, hs] at h
  exact h.symm.trans (right Q (Nat.le_max_right _ _))

/-- **With the text the question is decided**, by counting its ways. -/
def Check (text : Option (Raw 0)) (c : Count) : Bool := decide (∀ v, c.low v = ways text v)

theorem check_iff (Q : Query) (n budget : Nat) : Check Q.text (Q.count n budget) = true ↔ Q.Right n budget := decide_eq_true_iff

end Cleap.REP105
