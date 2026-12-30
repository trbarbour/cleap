import Cleap.Bridge.REP182Double
import Cleap.Tests.REP169Seven
import Cleap.Tests.REP171Two

/-!
# Cleap.Tests.REP182Three: tables where two of four spare words have the same fields, and views that fail (step REP182)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; results in doc/reports/REPORT-REP182.md. This module uses
`Cleap.Bridge.REP182Double` as another study would.

* **`of_table`** (an importing client): a table for seven fields with four tails too many, where the spare words have the masks `D`,
  `D`, `S` and `T`. Four rows show them, or `D` and one other mask are all fields and all but one, and the last one lacks two more.
* **`full_not`, `less_not`**: both orders of the masks occur in views that agree and that no four rows show. So the step can't be
  improved for views alone.
* **`five_not`**: with five fields in all masks the conclusion fails. So the premise is needed.
* `merged`: `S` and `T` are equal in a view, and four rows are found.
* `counts`: 798 masks for each order.
-/

namespace Cleap.Tests.REP182

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Double
open Cleap.Trace.Obs.FieldsEnv.Minority (says Sees)
open Cleap.Trace.Obs.FieldsEnv.Four (Parts Shows)
open Cleap.Trace.Obs.FieldsEnv.Support (sameBag sameBag_iff)
open Cleap.Tests.REP171 (all Family Agree)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Tables -/

/-- **At most four fields are in all masks** of the spare words of a table. Each of them has a tight face, and step REP94 allows four. -/
theorem few_of_table {α : Type} [DecidableEq α] {k : Nat} {ws ms : List (List α)} {xs : List α} (hn : xs.Nodup) (h₇ : xs.length = 7)
    (all : ∀ x, x ∈ xs) (h : Rest.More k ws xs) (M : Masks (Extra.spare ws xs) xs ms) :
    (xs.filter fun x => ms.all fun d => decide (x ∈ d)).length ≤ 4 := by
  refine REP94.four hn h₇ all (hn.sublist List.filter_sublist) (ws := ws) fun x hx => ?_
  obtain ⟨hx, inAll⟩ := List.mem_filter.mp hx
  refine Four.present_tight h hn (by omega) hx fun m hm ne w hw => ?_
  obtain ⟨d, hd, e⟩ := List.mem_map.mp ((M.shows m hm).mem_iff.mp (List.mem_map_of_mem hw))
  have := of_decide_eq_true (List.all_eq_true.mp inAll d hd)
  exact (mem_mask.mp (e ▸ mem_without.mpr ⟨this, Ne.symm ne⟩)).2

/-- **A table with four tails too many, and two spare words with the same fields.** Step REP180 is to give the masks and marks. -/
theorem of_table {α : Type} [DecidableEq α] {ws ms : List (List α)} {xs D S T : List α} (hn : xs.Nodup) (h₇ : xs.length = 7)
    (all : ∀ x, x ∈ xs) (h : Rest.More 4 ws xs) (M : Masks (Extra.spare ws xs) xs ms)
    (marks : ∀ q, ∃ rs, Marks (Extra.spare ws xs) xs ms q rs) (o : ms.Perm [D, D, S, T]) (DS : D ≠ S) (DT : D ≠ T) (ST : S ≠ T)
    (no : ¬ ∃ rows, Shows (Extra.spare ws xs) xs rows) :
    ∃ g, (Short xs D S T g ∨ Short xs D T S g) ∧ ∃ c x y, Odd (Extra.spare ws xs) xs D S T c x y ∧ (g :: six c x y).Nodup :=
  Twice.short ⟨Four.parts_spare h hn (by omega), hn, Nat.le_of_eq h₇.symm, M, marks, o, DS, DT, ST⟩ h₇ no (few_of_table hn h₇ all h M)

/-! ## Finite families -/

/-- The marks of a question, read off in a view where the masks are different. -/
def marksOf (P : Family) (D S T : List (Fin 7)) (q : Fin 7 × Fin 7) : List (List (Fin 7) × Bool) :=
  match base all D S T q q with
  | none => []
  | some n => (P n).map fun w => (([D, S, T].find? fun d => without n d = mask all w).getD [], says q w)

/-- The premises of the step, as a test. -/
def Fits (P : Family) (D S T : List (Fin 7)) : Prop :=
  Agree P ∧ (∀ d ∈ [D, S, T], mask all d = d) ∧ (∀ m, sameBag ((P m).map (mask all)) ([D, D, S, T].map (without m)) = true) ∧
    (∀ a b, sameBag ((marksOf P D S T (a, b)).map Prod.fst) [D, D, S, T] = true ∧ ∀ m, Sees m (a, b) →
      sameBag ((P m).map fun w => (mask all w, says (a, b) w)) ((marksOf P D S T (a, b)).map fun r => (without m r.1, r.2)) = true) ∧
    D ≠ S ∧ D ≠ T ∧ S ≠ T

instance (P : Family) (D S T : List (Fin 7)) : Decidable (Fits P D S T) := inferInstanceAs (Decidable (_ ∧ _))

theorem Fits.twice {P : Family} {D S T : List (Fin 7)} (h : Fits P D S T) : Twice P all [D, D, S, T] D S T := by
  obtain ⟨a, own, shows, marks, DS, DT, ST⟩ := h
  have p := REP171.parts_iff.mpr a
  refine ⟨⟨p.size, p.nodup, p.over, p.agree⟩, List.nodup_finRange 7, by decide, ⟨rfl, fun d hd => ?_, fun m _ => sameBag_iff.mp (shows m)⟩,
    fun q => ⟨marksOf P D S T q, sameBag_iff.mp (marks q.1 q.2).1, fun m _ s => sameBag_iff.mp ((marks q.1 q.2).2 m s)⟩, .refl _, DS, DT, ST⟩
  exact (List.mem_cons.mp hd).elim (fun e => own d (e ▸ .head _)) (own d)

/-- No rows of the one wording are none of the other. -/
theorem not_shown {P : Family} (h : ¬ ∃ rows, Anchors.Shows P all rows) : ¬ ∃ rows, Shows P all rows := h

/-! ## Both orders of the masks -/

/-- `D` is full, `S` lacks `0`, and `T` is empty. This is `lone` of step REP171: three exchanges, and in each view one is undone. -/
theorem full_fits : Fits REP171.lone all [1, 2, 3, 4, 5, 6] [] := by decide +kernel

theorem full_not : ¬ ∃ rows, Shows REP171.lone all rows := REP171.lone_not

/-- The three exchanges contradict each other: no word has two of them. -/
theorem full_odd : Odd REP171.lone all all [1, 2, 3, 4, 5, 6] [] (2, 1) (4, 3) (6, 5) := by decide +kernel

/-- **The step finds the shape by itself.** -/
theorem full_short : ∃ g, (Short all all [1, 2, 3, 4, 5, 6] [] g ∨ Short all all [] [1, 2, 3, 4, 5, 6] g) ∧
    ∃ c x y, Odd REP171.lone all all [1, 2, 3, 4, 5, 6] [] c x y ∧ (g :: six c x y).Nodup :=
  full_fits.twice.short (by decide) full_not (by decide +kernel)

/-- `D` lacks `0`, `S` is full, and `T` has the four fields `1` to `4`: the three exchanges without `0`, and all fields in order. -/
def less : Family := fun m => [1, 2, 3, 4].filter (· ≠ m) :: ([[0, 1, 2, 3, 4, 5, 6], [2, 1, 3, 4, 5, 6], [1, 2, 4, 3, 5, 6],
  [1, 2, 3, 4, 6, 5]].map (without m)).erase (if m = 0 then [1, 2, 3, 4, 5, 6] else without m [1, 2, 3, 4, 5, 6])

theorem less_fits : Fits less [1, 2, 3, 4, 5, 6] all [1, 2, 3, 4] := by decide +kernel

theorem less_not : ¬ ∃ rows, Shows less all rows :=
  REP171.not_glued (x := 0) (y := 5) less_fits.1 (by decide +kernel) 0 (4, 3) (6, 5) (by decide +kernel)

theorem less_odd : Odd less all [1, 2, 3, 4, 5, 6] all [1, 2, 3, 4] (2, 1) (4, 3) (6, 5) := by decide +kernel

theorem less_short : Short all [1, 2, 3, 4, 5, 6] all [1, 2, 3, 4] 0 := ⟨by decide, .inr (by decide), by decide⟩

/-! ## Where the premise or the conclusion fails -/

/-- Three exchanges of the five fields `0` to `4`, two of them of neighbours, and two words that lack `5` or `6`. In each view one of
the five changes is undone. -/
def crowded : Family := fun m => ([[1, 0, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 6],
  [0, 1, 2, 3, 4, 5]].map (without m)).erase (without m all)

/-- **With five fields in all masks the conclusion fails.** The views agree and no four rows show them, but `S` and `T` lack one field
each. In a table five tight faces would follow. -/
theorem crowded_not : Fits crowded all [0, 1, 2, 3, 4, 6] [0, 1, 2, 3, 4, 5] ∧
    ¬ (∃ g, Short all all [0, 1, 2, 3, 4, 6] [0, 1, 2, 3, 4, 5] g ∨ Short all all [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 6] g) ∧
    (all.filter fun x => [all, all, [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 5]].all fun d => decide (x ∈ d)).length = 5 := by
  refine ⟨by decide +kernel, fun ⟨g, h⟩ => ?_, by decide⟩
  have few : ∀ g, (all.filter fun x => decide (x ≠ g) && !decide (x ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 7)))).length < 2 ∧
    (all.filter fun x => decide (x ≠ g) && !decide (x ∈ ([0, 1, 2, 3, 4, 6] : List (Fin 7)))).length < 2 := by decide
  exact h.elim (fun h => Nat.not_le.mpr (few g).1 h.lacks) fun h => Nat.not_le.mpr (few g).2 h.lacks

theorem crowded_none : ¬ ∃ rows, Shows crowded all rows :=
  REP171.not_glued (x := 5) (y := 6) crowded_not.1.1 (by decide +kernel) 5 (3, 2) (4, 3) (by decide +kernel)

/-- `S` and `T` differ only in `6`, so they are equal in the view of `6`. `D` is there twice, with two exchanges in one word. -/
def merged : Family := REP171.left [all, [1, 0, 2, 3, 4, 6, 5], [2, 1, 4], [1, 2, 4, 6]]

theorem merged_fits : Fits merged all [1, 2, 4] [1, 2, 4, 6] ∧ ¬ Good all [1, 2, 4] [1, 2, 4, 6] 6 := by decide +kernel

/-- **The step finds four rows itself.** -/
theorem merged_shown : ∃ rows, Shows merged all rows := by
  have no : ∀ a b a' b', ¬ Odd merged all all [1, 2, 4] [1, 2, 4, 6] (1, 0) (a, b) (a', b') := by decide +kernel
  exact ⟨_, merged_fits.1.twice.shows (c := (1, 0)) (.inl (by decide +kernel)) fun x y => no x.1 x.2 y.1 y.2⟩

/-- **The premises can fail**: the mask that is there twice can't be `S`. -/
theorem wrong_masks : ¬ Fits merged [1, 2, 4] all [1, 2, 4, 6] := by decide +kernel

/-! ## The masks that are left -/

/-- All sets of fields, in order. -/
def sets : List (Fin 7) → List (List (Fin 7))
  | [] => [[]]
  | x :: l => sets l ++ (sets l).map (x :: ·)

/-- For one order of the masks: the pairs of the one field and the fourth mask. -/
def left (full : Bool) : List (Fin 7 × List (Fin 7)) := all.flatMap fun g => ((sets all).filter fun w =>
  decide (2 ≤ (all.filter fun x => decide (x ≠ g) && !decide (x ∈ w)).length) &&
    decide (w ≠ if full then all else without g all)).map (g, ·)

/-- **798 for each order**: seven fields, and a mask that lacks two of six. `scripts/rep182/masks.py` counts them from the first
conditions, over all triples of masks. -/
theorem counts : (left true).length = 798 ∧ (left false).length = 798 := by decide +kernel

/-- `left` has just what the step allows. -/
theorem counted {g : Fin 7} {w : List (Fin 7)} (h : w ∈ sets all) : ((g, w) ∈ left true ↔ Short all all (without g all) w g) ∧
    ((g, w) ∈ left false ↔ Short all (without g all) all w g) := by
  have wide {g w} (h : 2 ≤ (all.filter fun x => decide (x ≠ g) && !decide (x ∈ w)).length) : w ≠ all ∧ w ≠ without g all := by
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> clear e <;> revert g <;> decide
  have mem (b : Bool) : (g, w) ∈ left b ↔ 2 ≤ (all.filter fun x => decide (x ≠ g) && !decide (x ∈ w)).length := by
    unfold left
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨g', _, m⟩
      obtain ⟨w', m', e⟩ := List.mem_map.mp m
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have m := (List.mem_filter.mp m').2
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp m).1
    · refine fun l => ⟨g, List.mem_finRange g, List.mem_map_of_mem (List.mem_filter.mpr ⟨h, Bool.and_eq_true_iff.mpr ⟨decide_eq_true l, ?_⟩⟩)⟩
      cases b
      · exact decide_eq_true (wide l).2
      · exact decide_eq_true (wide l).1
  exact ⟨(mem true).trans ⟨fun l => ⟨List.mem_finRange g, .inl ⟨rfl, rfl⟩, l⟩, fun s => s.lacks⟩,
    (mem false).trans ⟨fun l => ⟨List.mem_finRange g, .inr ⟨rfl, rfl⟩, l⟩, fun s => s.lacks⟩⟩

end Cleap.Tests.REP182

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.lift
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.lift₄' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.lift₄
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.count₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.count₄
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.toNat_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.toNat_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.third' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.third
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.count₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.count₃
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.count₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.count₂
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.count_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.count_three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.shorter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.shorter
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.pair_through' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.pair_through
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.pair_flat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.pair_flat
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.pair_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.pair_comm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.few_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.few_pairs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.mem_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.mem_mask
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.same_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.same_mask
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.off' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.off
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.one_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.one_field
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.not_three' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.not_three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.differ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.differ
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.own
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.view
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.good
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.total
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.says_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.says_field
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.steady_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.steady_pair
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.base_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.base_spec
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.View.count_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.View.count_pair
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.joint_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.joint_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.lone_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.lone_S
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.lone_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.lone_T
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.pair_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.pair_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.pair_le_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.pair_le_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.some_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.some_pair
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.joint_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.joint_comm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.fields
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.unseen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.unseen
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.rows_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.rows_pair
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.shows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.short_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.short_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Double.Twice.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Double.Twice.short
/-- info: 'Cleap.Tests.REP182.few_of_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.few_of_table
/-- info: 'Cleap.Tests.REP182.of_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.of_table
/-- info: 'Cleap.Tests.REP182.Fits.twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.Fits.twice
/-- info: 'Cleap.Tests.REP182.not_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.not_shown
/-- info: 'Cleap.Tests.REP182.full_fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.full_fits
/-- info: 'Cleap.Tests.REP182.full_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.full_not
/-- info: 'Cleap.Tests.REP182.full_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.full_odd
/-- info: 'Cleap.Tests.REP182.full_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.full_short
/-- info: 'Cleap.Tests.REP182.less_fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.less_fits
/-- info: 'Cleap.Tests.REP182.less_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.less_not
/-- info: 'Cleap.Tests.REP182.less_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.less_odd
/-- info: 'Cleap.Tests.REP182.less_short' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.less_short
/-- info: 'Cleap.Tests.REP182.crowded_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.crowded_not
/-- info: 'Cleap.Tests.REP182.crowded_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.crowded_none
/-- info: 'Cleap.Tests.REP182.merged_fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.merged_fits
/-- info: 'Cleap.Tests.REP182.merged_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.merged_shown
/-- info: 'Cleap.Tests.REP182.wrong_masks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.wrong_masks
/-- info: 'Cleap.Tests.REP182.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.counts
/-- info: 'Cleap.Tests.REP182.counted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP182.counted
