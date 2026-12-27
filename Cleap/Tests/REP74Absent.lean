import Cleap.Tests.REP74First
import Cleap.Tests.REP74Last

/-!
# Cleap.Tests.REP74Absent: only the empty tail can be absent (step REP74)

doc/TASK-LEAN-AFTER-867.md.

* **`only_empty`**: for seven fields, from the premise that the six normal tight tables are all there are.
* `six_tight`: the six are tight tables, so the premise isn't about tables that don't exist.
* `four₃_ok`, `four₄_ok`: with four fields there are tables without a tail of three and of four fields.
* The checks that must fail: a demand without one of its words, a false quota, a case left out, a list of faces left out.
-/

namespace Cleap.Tests.REP74

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Absent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The other absent words, and the result -/

theorem cases_ok : plan.Cases six 6 := Plan.cases (apart := [[0, 1], [4, 5]])
  (certs% "10 54 12 21 13 31 23 32 24 42 34 43 123 132 213 231 312 321 234 243 324 342 423 432") (by decide +kernel)
  (fun j k a _ => ⟨fun h => by
      rcases List.mem_cons.mp h with e | h
      · cases e; exact first_case
      · cases List.mem_singleton.mp h; exact last_case,
    fun h => by
      rcases List.mem_cons.mp h with e | h
      · cases e; exact absurd a (by decide)
      · cases List.mem_singleton.mp h; exact absurd a (by decide)⟩)
  (by decide)

/-- **With seven fields no table lacks a tail that isn't empty**, if there are no other normal tight tables for six
fields than the six. -/
theorem only_empty (C : Complete six 6) {c : Ty} (h : (Leaf.all c).length = 7) {ws : List (List (Leaf c))}
    {w : List (Leaf c)} (hw : w.Nodup) (S : Surplus ws w (Leaf.all c)) : w = [] :=
  absent_nil C plan_ok cases_ok (nodup_all c) h (fun x => x.mem_all) hw S

/-! ## The six tables are what the premise says -/

/-- The 326 words of a table. -/
def tails (t : Tree Word) : List Word := (List.range 326).map t.at

/-- The premise speaks of tables that there are: each of the six is tight, and its pairs run forwards. -/
theorem six_tight : ∀ t ∈ six, Tight (tails t) (List.range 6) ∧ Runs (tails t) (List.range 6) := by
  have : (six.all fun t => quick (tails t) (List.range 6) && decide ((tails t).length ≤ low 6) &&
      decide (Runs (tails t) (List.range 6))) = true := by decide +kernel
  intro t ht
  have h := and_iff.mp (List.all_eq_true.mp this t ht)
  exact ⟨(tight_quick (range_nodup 6) (by decide)).mpr h.1, of_decide_eq_true h.2⟩

/-! ## A smaller number of fields: such tables exist -/

/-- With four fields there is a table without `0, 1, 2`. -/
def four₃ : List Word :=
  [[], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [0, 2, 1], [1, 2, 0], [3, 1, 0], [3, 2, 0], [3, 2, 1], [0, 1, 2, 3],
      [0, 3, 1, 2], [1, 3, 0, 2], [2, 1, 0, 3], [2, 3, 0, 1]]

/-- And one without `0, 1, 2, 3`. -/
def four₄ : List Word :=
  [[], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [2, 1, 0], [3, 1, 0], [3, 2, 0], [3, 2, 1], [0, 1, 3, 2], [0, 2, 1,
      3], [1, 0, 2, 3], [1, 2, 3, 0], [2, 0, 3, 1], [3, 0, 1, 2]]

theorem four₃_ok : Surplus four₃ [0, 1, 2] (Upto 3) :=
  surplus_of (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem four₄_ok : Surplus four₄ [0, 1, 2, 3] (Upto 3) :=
  surplus_of (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- So the result needs more than four fields. -/
theorem not_for_four : ¬ ∀ (ws : List Word) (w : Word), w.Nodup → Surplus ws w (Upto 3) → w = [] :=
  fun h => nomatch h _ _ (by decide) four₃_ok

/-- **A false quota**: with one tail for each demand instead of two, `four₃` doesn't pass, and without a tail it has a gap. -/
theorem four₃_not_tight : ¬ Tight four₃ (Upto 3) := by
  rw [tight_quick (range_nodup 4) (by decide)]
  decide +kernel

/-! ## Checks that must fail -/

/-- The certificates for one small case: the absent word is `6, 1, 0`. -/
def small : Certs := certs% "10"

theorem small_ok : caseOk six 6 [] small (plan.two' 0 1) [1, 0] = true := by decide +kernel

def onEach {β : Type} (f : β → β) : Tree β → Tree β
  | .leaf c => .leaf (f c)
  | .two l r => .two (onEach f l) (onEach f r)

/-- Each demand without its last word. -/
def omit₁ (b : Book) : Book := ⟨b.bits, b.entries, onEach (fun c => ⟨c.letter, c.rest, c.but, c.out,
    c.kids.dropLast⟩) b.clauses, b.starts⟩

/-- The certificates with a change in each book. -/
def change (f : Book → Book) (cs : Certs) : Certs := cs.map fun c => (c.1, f c.2.1, c.2.2)

/-- **An omitted branch**: a demand without one of its words. -/
theorem omitted_branch : caseOk six 6 [] (change omit₁ small) (plan.two' 0 1) [1, 0] = false := by decide +kernel

/-- **A false quota**: that a demand of the absent word has its one word is refused as a reason. -/
theorem false_quota : bitOk 6 [6, 1, 0] (.full 0 [6, 1]) = false ∧ bitOk 6 [6, 1, 0] (.full 0 [1, 6]) = true := by decide

/-- For a demand of another word there need not be a second one. -/
theorem false_second (t : Trie) (b : Tree Bit) : clauseOk 6 [6, 1, 0] b t ⟨0, [1, 6], some [1, 6], 0, []⟩ = false := rfl

/-- A case is left out. -/
theorem omitted_case : caseOk six 6 [] (small.map fun c => (c.1, c.2.1, c.2.2.dropLast)) (plan.two' 0 1) [1, 0] = false := by
  decide +kernel

/-- A list of faces is left out of the plan. -/
theorem omitted_faces : Plan.nearOk six 6 { plan with near := plan.near.map fun l => l.map List.dropLast } = false := by
  decide +kernel

/-- **The numbers**: 172 pairs of faces fit, 430 triples and 8 quadruples. -/
theorem counts : (plan.near.map fun l => (l.map List.length).sum).sum = 172 ∧
    (plan.two.map fun l => (l.map List.length).sum).sum = 430 ∧
    (plan.three.map fun l => (l.map fun l => (l.map List.length).sum).sum).sum = 8 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.surplus_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.surplus_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.without_nodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.without_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.without_over' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.without_over
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.each' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Surplus.each
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.once' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Surplus.once
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.other' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Surplus.other
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Surplus.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Surplus.three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Surplus.map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.congr' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Surplus.congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.beq_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.beq_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.same_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.same_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.not_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.not_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.has_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.has_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.not_has' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.not_has
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.era_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.era_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.mem_puts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.mem_puts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.and_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.and_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.fine_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.fine_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.lacks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.lacks_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Tree.all_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Tree.all_at
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Trie.all_find' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Trie.all_find
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.upto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.upto
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Hint.ok_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Hint.ok_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sift_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sift_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.setBits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.setBits_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.allServe_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.allServe_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.dead
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.choose
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.branch_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.branch_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.covers_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.covers_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.ask_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.ask_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sweep_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sweep_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.claims_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.claims_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Case.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Case.sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.allOk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.allOk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.range_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.range_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.range_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.range_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.perm_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.perm_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.nth_move' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.nth_move
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.ren_back' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.ren_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.order
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.runs_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.runs_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.runs_mono' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.runs_mono
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.face_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.face_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.range_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.range_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.normal_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.normal_form
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.known_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.known_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sameFaces_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sameFaces_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sameLists_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sameLists_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.mem_above' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.mem_above
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.face_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.face_order
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.faces_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.faces_there
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.mem_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.mem_more
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.First.append' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.First.append
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Plan.grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Plan.grow
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.ne_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.ne_more
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.sift_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.sift_sub
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.ne_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.ne_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.all_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.all_range
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.all_above' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.all_above
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Plan.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Plan.covers
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.refuted
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.refuted_nil' does not depend on any axioms -/
#guard_msgs in #print axioms FieldsEnv.Absent.refuted_nil
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.mem_orders₃' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.mem_orders₃
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.case_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.case_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Plan.cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.Plan.cases
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.absent_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.absent_empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.pos_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms FieldsEnv.Absent.pos_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.pos_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.pos_list
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.absent_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Absent.absent_nil
/-- info: 'Cleap.Tests.REP74.near_ok' does not depend on any axioms -/
#guard_msgs in #print axioms near_ok
/-- info: 'Cleap.Tests.REP74.two_ok' does not depend on any axioms -/
#guard_msgs in #print axioms two_ok
/-- info: 'Cleap.Tests.REP74.three_ok' does not depend on any axioms -/
#guard_msgs in #print axioms three_ok
/-- info: 'Cleap.Tests.REP74.four_ok' does not depend on any axioms -/
#guard_msgs in #print axioms four_ok
/-- info: 'Cleap.Tests.REP74.plan_ok' does not depend on any axioms -/
#guard_msgs in #print axioms plan_ok
/-- info: 'Cleap.Tests.REP74.first_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_case
/-- info: 'Cleap.Tests.REP74.last_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last_case
/-- info: 'Cleap.Tests.REP74.cases_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cases_ok
/-- info: 'Cleap.Tests.REP74.only_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms only_empty
/-- info: 'Cleap.Tests.REP74.six_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_tight
/-- info: 'Cleap.Tests.REP74.four₃_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four₃_ok
/-- info: 'Cleap.Tests.REP74.four₄_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four₄_ok
/-- info: 'Cleap.Tests.REP74.not_for_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_for_four
/-- info: 'Cleap.Tests.REP74.four₃_not_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four₃_not_tight
/-- info: 'Cleap.Tests.REP74.small_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms small_ok
/-- info: 'Cleap.Tests.REP74.omitted_branch' depends on axioms: [propext] -/
#guard_msgs in #print axioms omitted_branch
/-- info: 'Cleap.Tests.REP74.false_quota' does not depend on any axioms -/
#guard_msgs in #print axioms false_quota
/-- info: 'Cleap.Tests.REP74.false_second' does not depend on any axioms -/
#guard_msgs in #print axioms false_second
/-- info: 'Cleap.Tests.REP74.omitted_case' depends on axioms: [propext] -/
#guard_msgs in #print axioms omitted_case
/-- info: 'Cleap.Tests.REP74.omitted_faces' does not depend on any axioms -/
#guard_msgs in #print axioms omitted_faces
/-- info: 'Cleap.Tests.REP74.counts' does not depend on any axioms -/
#guard_msgs in #print axioms counts

end Cleap.Tests.REP74
