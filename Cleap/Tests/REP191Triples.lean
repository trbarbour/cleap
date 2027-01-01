import Cleap.Bridge.REP191Pair
import Cleap.Tests.REP110Three
import Cleap.Tests.REP150Six

/-!
# Cleap.Tests.REP191Triples: a field that two absent lists lack, one of them with three fields (step REP191)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP191"; results in doc/reports/REPORT-REP191.md. A table for six fields lacks
just `p` and `q`, and `p` has three fields.

* **`three_one`, `three_two`**: `q` doesn't have three fields too if one or two of them are common. **`three_three`**:
  nor if all are. So two lists of three fields have none in common, `apart`.
* `four_two`, `four_three`: `q` doesn't have four fields if two or three of them are common.
* **`disjoint`**: a table that lacks `0, 1, 2` and `3, 4, 5`. So `Only 3 3 0 []` is false, and `[3, 4, 5]` stays.
* **`no_field`**: in seven fields: no field is lacking in just two of the lists if these two have three fields each and
  share one.
* Controls: `counted`: how many lists each group has. `classes`: how many of them are left by reading backwards and
  exchange. `five_fields`: with five fields two lists of three fields can share one. `needs_refutation`, `needs_empty`.

Steps REP150 and REP110 have the searches. No certificate is new here.
-/

namespace Cleap.Tests.REP191

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Two
open Absent (Word)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false

/-! ## The lists that step REP150 refutes -/

theorem refuted : ∀ u ∈ REP150.searched ++ REP150.longer, Refuted 3 u := fun u hu ws S =>
  (List.mem_append.mp hu).elim (fun h => REP150.searched_none u h ws S) fun h => REP150.longer_none u h ws S

/-- **Two absent lists of three fields don't have just one field in common.** -/
theorem three_one : Only 3 3 1 [] := only_of (by decide) (by decide +kernel) refuted

/-- **Nor just two.** -/
theorem three_two : Only 3 3 2 [] := only_of (by decide) (by decide +kernel) refuted

/-- **Nor all three**, by step REP110. -/
theorem three_three : Only 3 3 3 [] := only_of (us := (cases 3 3 3)) (by decide) (by decide +kernel) fun u hu ws S => by
  have k : ∀ u ∈ cases 3 3 3, u.Nodup ∧ ∀ x ∈ List.range 6, x ∈ List.range 3 ↔ x ∈ u := by decide +kernel
  have o : ∀ u ∈ cases 3 3 3, (∀ x ∈ u, x ∈ List.range 6) := by decide +kernel
  exact REP110.not_same_three (Absent.range_nodup 6) (Nat.le_refl 6) S (Absent.range_nodup 3) (k u hu).1
      (by decide) rfl fun x =>
    ⟨fun h => ((k u hu).2 x (List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp h) (by decide)))).mp h,
      fun h => ((k u hu).2 x (o u hu x h)).mpr h⟩

theorem four_two : Only 3 4 2 [] := only_of (by decide) (by decide +kernel) refuted
theorem four_three : Only 3 4 3 [] := only_of (by decide) (by decide +kernel) refuted

/-- The first group has one list only. -/
theorem three_none : Only 3 3 0 [[3, 4, 5]] := only_of (us := []) (by decide) (by decide +kernel) nofun

/-- **Two absent lists of three fields have no field in common**, if a table for six fields lacks no other. -/
theorem apart {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α} (S : Lacks ws [p, q] xs) (hx : xs.Nodup)
    (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 3)
    (lq : q.length = 3) : ∀ x ∈ q, x ∉ p := fun x hx' h => by
  have le : common p q ≤ 3 := lq ▸ List.length_filter_le _ _
  have pos : 0 < common p q := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx', decide_eq_true h⟩)
  have go {c : Nat} (o : Only 3 3 c []) (e : common p q = c) : False :=
    nomatch o α ws xs p q hx h₆ hp hq op oq S lp lq e
  rcases (by omega : common p q = 1 ∨ common p q = 2 ∨ common p q = 3) with e | e | e
  · exact go three_one e
  · exact go three_two e
  · exact go three_three e

/-! ## Seven fields -/

/-- **Seven fields**, with any absent lists: if just two of them lack a field and have three fields each, they have no
common field. -/
theorem no_field {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs p q : List α} (E : Rest.Lists.Extras ws xs rs)
    (hn : xs.Nodup)
    (h₇ : xs.length = 7) (ne : ∀ r ∈ rs, r ≠ []) {x : α} (hx : x ∈ xs) (h : Rest.left x rs = [p, q]) (lp : p.length = 3)
    (lq : q.length = 3) : ∀ y ∈ q, y ∉ p := by
  have mp : p ∈ Rest.left x rs := h ▸ .head _
  have mq : q ∈ Rest.left x rs := h ▸ .tail _ (.head _)
  have over {r : List α} (h : r ∈ Rest.left x rs) : ∀ y ∈ r, y ∈ without x xs := fun y hy =>
    mem_without.mpr ⟨(E.clean r (Rest.mem_left.mp h).1).2 y hy, fun e => (Rest.mem_left.mp h).2 (e ▸ hy)⟩
  exact apart (face E hn ne h) (hn.sublist List.filter_sublist) (Nat.succ.inj ((without_length hn hx).trans h₇))
    (E.clean p (Rest.mem_left.mp mp).1).1 (E.clean q (Rest.mem_left.mp mq).1).1 (over mp) (over mq) lp lq

/-! ## The pair that is possible -/

/-- A table that lacks `0, 1, 2` and `3, 4, 5`. The kernel has checked it in step REP150. -/
theorem disjoint : ∃ ws, Lacks ws [[0, 1, 2], [3, 4, 5]] (List.range 6) :=
  ⟨_, REP150.possible _ (List.mem_cons_self)⟩

/-- So the group without a common field can't be excluded. -/
theorem not_all : ¬ Only 3 3 0 [] := fun h => by
  obtain ⟨ws, S⟩ := disjoint
  exact nomatch h Nat ws (List.range 6) [0, 1, 2] [3, 4, 5] (Absent.range_nodup 6) rfl (by decide) (by decide)
      (by decide) (by decide) S
    rfl rfl rfl

/-! ## Controls -/

/-- **How many tails such a table has** (by `size`), and **how many lists each group has**, as the note counts them. -/
theorem counted : low 6 + 2 = 328 ∧ [cases 3 3 0, cases 3 3 1, cases 3 3 2, cases 3 3 3, cases 3 4 2,
    cases 3 4 3].map List.length = [1, 9, 18, 6, 36, 24] := by
  decide +kernel

/-- **What reading backwards and exchange leave**: twelve of the 27 lists with one or two common fields are searched. -/
theorem classes : ((cases 3 3 1 ++ cases 3 3 2).filter fun r => REP150.searched.contains r).length = 12 ∧
    covered 3 3 1 [] REP150.searched = true ∧ covered 3 3 2 [] REP150.searched = true := by decide +kernel

/-- **Each refutation is needed**: without the one for `0, 3, 4`, or for `0, 1, 3`, the lists aren't covered. -/
theorem needs_refutation : covered 3 3 1 [] (REP150.searched.erase [0, 3, 4]) = false ∧
    covered 3 3 2 [] (REP150.searched.erase [0, 1, 3]) = false := by decide +kernel

/-- The disjoint pair isn't covered by what is refuted. -/
theorem open_group : covered 3 3 0 [] (REP150.searched ++ REP150.longer) = false := by decide +kernel

/-- **With five fields two absent lists of three fields can share a field**, so the number of fields matters. -/
theorem five_fields : ∃ ws, Lacks ws [[0, 1, 2], [0, 3, 4]] (List.range 5) := ⟨_, REP150.five_possible.1⟩

/-- `label` and `common` on an example with other names. -/
theorem labelled : label [7, 2, 9] [4, 9, 7, 1] = [3, 2, 0, 4] ∧ common [7, 2, 9] [4, 9, 7, 1] = 2 := by decide

end Cleap.Tests.REP191

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Two.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Two.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Two.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Two.counts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Two.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Two.size
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Two.only_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Two.only_of
/-- info: 'Cleap.Tests.REP191.three_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.three_one
/-- info: 'Cleap.Tests.REP191.three_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.three_two
/-- info: 'Cleap.Tests.REP191.three_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.three_three
/-- info: 'Cleap.Tests.REP191.four_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.four_two
/-- info: 'Cleap.Tests.REP191.four_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.four_three
/-- info: 'Cleap.Tests.REP191.three_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.three_none
/-- info: 'Cleap.Tests.REP191.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.apart
/-- info: 'Cleap.Tests.REP191.no_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.no_field
/-- info: 'Cleap.Tests.REP191.disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.disjoint
/-- info: 'Cleap.Tests.REP191.not_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.not_all
/-- info: 'Cleap.Tests.REP191.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.counted
/-- info: 'Cleap.Tests.REP191.classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.classes
/-- info: 'Cleap.Tests.REP191.needs_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.needs_refutation
/-- info: 'Cleap.Tests.REP191.open_group' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.open_group
/-- info: 'Cleap.Tests.REP191.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.five_fields
/-- info: 'Cleap.Tests.REP191.labelled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP191.labelled
