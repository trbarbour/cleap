import Cleap.Bridge.REP140Three
import Cleap.Bridge.REP171Anchors

/-!
# Cleap.Tests.REP171Two: four spare words from two different presences, and two families without them (step REP171)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; results in doc/reports/REPORT-REP171.md. This module uses
`Cleap.Bridge.REP171Anchors` as another study would.

* **`of_table`** (an importing client): a table with four tails too many and two presences that differ. Four rows show its spare lists,
  or a pair of questions fails the test.
* **`five_not`**: a family that agrees, with three presences that vary, and no four rows show it. It needs five words with one change
  each, and every view needs only four.
* **`lone_not`**: another one, where all seven presences vary and one word is empty. The other three words have three questions that
  are pairwise like `100`, `010` and `001`.
* `twice`: two equal words are no obstacle. `turned`: two words that no presence tells apart are.
* `same_presence`, `spoilt`: the premises can fail. `four_rows`: three columns at a time are needed for four rows.
-/

namespace Cleap.Tests.REP171

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Anchors
open Cleap.Trace.Obs.FieldsEnv.Minority (says Sees)
open Cleap.Trace.Obs.FieldsEnv.Support (sameBag sameBag_iff)

attribute [-instance] Fin.instLinearOrderPackage

/-- **The spare lists of a table with four tails too many.** -/
theorem of_table {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} (hn : xs.Nodup) (h₇ : 7 ≤ xs.length)
    (h : Rest.More 4 ws xs) {x y : α} (hd : Two (Extra.spare ws xs) xs x y) :
    let P := Extra.spare ws xs
    (∃ rows, Shows P xs rows) ∨ ∃ m ∈ xs, ∃ q ∈ asks xs, ∃ r ∈ asks xs, Sees m q ∧ Sees m r ∧
      (P m).countP (fun w => says q w && says r w) ≠ (glue₄ P xs x y).countP fun t => t q && t r := by
  intro P
  obtain ⟨four, fit⟩ := Rest.spare_fit h hn (Nat.le_trans (by decide) h₇)
  have tail {m : α} (hm : m ∈ xs) {v : List α} (hv : v ∈ P m) : ∃ w ∈ ws, without m w = v :=
    List.mem_map.mp ((Extra.spare_perm hn h.passes hm).mem_iff.mpr (List.mem_append_right _ hv))
  have T : Parts 4 P xs := by
    refine ⟨four, fun m hm v hv => ?_, fun m hm v hv x hx => ?_, fit⟩
    · obtain ⟨w, hw, rfl⟩ := tail hm hv
      exact (h.nodup w hw).sublist List.filter_sublist
    · obtain ⟨w, hw, rfl⟩ := tail hm hv
      exact ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  by_cases c : ∃ m ∈ xs, ∃ q ∈ asks xs, ∃ r ∈ asks xs, Sees m q ∧ Sees m r ∧
      (P m).countP (fun w => says q w && says r w) ≠ (glue₄ P xs x y).countP fun t => t q && t r
  · exact .inr c
  · exact .inl ((glued_iff T hn h₇ hd).mpr (pairs_of_asks T fun m hm q hq r hr mq mr => Decidable.byContradiction fun ne =>
      c ⟨m, hm, q, hq, r, hr, mq, mr, ne⟩))

/-! ## Families for seven fields -/

/-- All fields. -/
abbrev all : List (Fin 7) := List.finRange 7

/-- Some words for each field. -/
abbrev Family : Type := Fin 7 → List (List (Fin 7))

/-- Whether a family agrees, as a test. -/
def Agree (P : Family) : Prop := (∀ m, (P m).length = 4 ∧ ∀ w ∈ P m, w.Nodup ∧ ∀ x ∈ w, x ≠ m) ∧
  ∀ i j, i ≠ j → sameBag ((P i).map (without j)) ((P j).map (without i)) = true

instance (P : Family) : Decidable (Agree P) := inferInstanceAs (Decidable (_ ∧ _))

theorem parts_iff {P : Family} : Parts 4 P all ↔ Agree P :=
  ⟨fun h => ⟨fun m => have hm := List.mem_finRange m
      ⟨h.size m hm, fun w hw => ⟨h.nodup m hm w hw, fun x hx => (h.over m hm w hw x hx).2⟩⟩,
    fun i j e => sameBag_iff.mpr (h.agree i (List.mem_finRange i) j (List.mem_finRange j) e)⟩,
  fun h => ⟨fun m _ => (h.1 m).1, fun m _ w hw => ((h.1 m).2 w hw).1, fun m _ w hw x hx =>
    ⟨List.mem_finRange x, ((h.1 m).2 w hw).2 x hx⟩, fun i _ j _ e => sameBag_iff.mp (h.2 i j e)⟩⟩

/-- With seven fields one pair that fails is enough. -/
theorem not_glued {P : Family} {x y : Fin 7} (h : Agree P) (hd : Two P all x y) (m : Fin 7) (q r : Fin 7 × Fin 7)
    (bad : Sees m q ∧ Sees m r ∧ (P m).countP (fun w => says q w && says r w) ≠ (glue₄ P all x y).countP fun t => t q && t r) :
    ¬ ∃ rows, Shows P all rows := fun s =>
  bad.2.2 ((glued_iff (parts_iff.mpr h) (List.nodup_finRange 7) (by decide) hd).mp s m (List.mem_finRange m) q r bad.1 bad.2.1)

/-! ## Three presences that vary aren't enough -/

/-- Five words with one change each: a field is missing, or two neighbours are exchanged.
Without any field one of the five has no change left. It is taken out. -/
def five : Family := fun m => ([[1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6],
  [0, 1, 2, 3, 4, 6, 5]].map (without m)).erase (without m all)

theorem five_parts : Agree five := by decide +kernel

/-- **The presences of `0`, `1` and `2` vary, and any two of them differ.** The others are in every word. -/
theorem five_presences : Two five all 0 1 ∧ Two five all 0 2 ∧ Two five all 1 2 ∧
    ∀ m, ∀ w ∈ five m, ∀ x ∈ [3, 4, 5, 6], x ≠ m → x ∈ w := by decide +kernel

/-- **No four rows show it.** Without `0` no word has both exchanges, but the candidate has a row with both. -/
theorem five_not : ¬ ∃ rows, Shows five all rows := not_glued five_parts five_presences.1 0 (4, 3) (6, 5) (by decide +kernel)

/-! ## An empty word and an obstructed triple -/

/-- The empty word, and three words with one change each, for four changes: `0` is missing, or two neighbours are exchanged. -/
def lone : Family := fun m => [] :: ([[1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6],
  [0, 1, 2, 3, 4, 6, 5]].map (without m)).erase (without m all)

theorem lone_parts : Agree lone := by decide +kernel

/-- **All seven presences vary**, and that of `0` differs from every other one. -/
theorem lone_presences : Two lone all 0 1 ∧ ∀ x ∈ [1, 2, 3, 4, 5, 6], Two lone all 0 x := by decide +kernel

/-- **No four rows show it.** -/
theorem lone_not : ¬ ∃ rows, Shows lone all rows := not_glued lone_parts lone_presences.1 0 (4, 3) (6, 5) (by decide +kernel)

/-- The three exchanges, asked without the field `0`: of the words that aren't empty each has one, as in `100`, `010`, `001`. -/
theorem lone_triangle : sameBag ((lone 0).map (answers [(2, 1), (4, 3), (6, 5)]))
    [[false, false, false], [true, false, false], [false, true, false], [false, false, true]] = true := by decide +kernel

/-! ## Repeated and similar words -/

/-- What is left of four words. -/
def left (rs : List (List (Fin 7))) : Family := fun m => rs.map (without m)

/-- The rows as finite lists of answers. -/
def table (rows : List (Row (Fin 7))) : List (List Bool) := rows.map fun r => (asks all).map r

/-- **Two equal words**: no question splits them, and the candidate has their row twice. -/
theorem twice : let rs := [all, all, [1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6]]
    Two (left rs) all 0 1 ∧ anchor (left rs) all [(0, 0), (1, 1)] = [(0, 0), (1, 1)] ∧
      sameBag (table (glue₄ (left rs) all 0 1)) (rs.map (answers (asks all))) = true := by decide +kernel

/-- **Two words with the same fields**: an exchange tells them apart, and another exchange is put into the right one. -/
theorem turned : let rs := [all, [0, 1, 2, 4, 3, 6, 5], [1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6]]
    Two (left rs) all 0 1 ∧ (anchor (left rs) all [(0, 0), (1, 1)]).length = 3 ∧
      sameBag (table (glue₄ (left rs) all 0 1)) (rs.map (answers (asks all))) = true := by decide +kernel

/-! ## Where the premises fail -/

/-- **Presences that are always equal** aren't different. That is step REP172's case. -/
theorem same_presence : ¬ Two (left [[], [], all, all]) all 0 1 := by decide +kernel

/-- One word changed, and the family doesn't agree. -/
theorem spoilt : ¬ Agree fun m =>
    if m = 0 then [[1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6], [1, 3, 4, 5, 6], [1, 2, 4, 3, 5, 6]] else five m := by
  decide +kernel

/-- **Four rows aren't determined by two columns at a time**: the even rows and the odd rows. So the bound `2 ^ t` is sharp. -/
theorem four_rows : let A := [[false, false, false], [false, true, true], [true, false, true], [true, true, false]]
    let B := [[true, true, true], [true, false, false], [false, true, false], [false, false, true]]
    let at_ (r : List Bool) (i : Nat) := r.getD i false
    (∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], yes at_ A [i, j] = yes at_ B [i, j]) ∧ yes at_ A [0, 1, 2] ≠ yes at_ B [0, 1, 2] := by
  decide +kernel

end Cleap.Tests.REP171

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.yes_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.yes_split
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.yes_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.yes_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.few_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.few_rows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.Like.yes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.Like.yes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.answers_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.answers_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.share' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.share
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.free_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.free_spec
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.row_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.row_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.seen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.seen
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.candidate_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.candidate_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.countP_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.countP_split
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.half
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.half'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.half'
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.cells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.cells
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.cell_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.cell_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.Like.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.Like.count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.cells_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.cells_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.two_cells' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.two_cells
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.Different.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.Different.three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.shows_of_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.shows_of_pairs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.Shows.pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.Shows.pairs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.covers
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.shows_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.shows_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.Different.move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.Different.move
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.apart
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.mem_asks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.mem_asks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.Splits.asked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.Splits.asked
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.anchors_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.anchors_of_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.pairs_of_asks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.pairs_of_asks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.anchor_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.anchor_spec
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.anchor_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.anchor_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.spare_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.spare_field
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.anchor_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.anchor_room
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.glued_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.glued_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.glued_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.glued_unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.glued_nine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.glued_nine
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Anchors.glued_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Anchors.glued_two
/-- info: 'Cleap.Tests.REP171.of_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.of_table
/-- info: 'Cleap.Tests.REP171.parts_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.parts_iff
/-- info: 'Cleap.Tests.REP171.not_glued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.not_glued
/-- info: 'Cleap.Tests.REP171.five_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.five_parts
/-- info: 'Cleap.Tests.REP171.five_presences' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.five_presences
/-- info: 'Cleap.Tests.REP171.five_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.five_not
/-- info: 'Cleap.Tests.REP171.lone_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.lone_parts
/-- info: 'Cleap.Tests.REP171.lone_presences' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.lone_presences
/-- info: 'Cleap.Tests.REP171.lone_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.lone_not
/-- info: 'Cleap.Tests.REP171.lone_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.lone_triangle
/-- info: 'Cleap.Tests.REP171.twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.twice
/-- info: 'Cleap.Tests.REP171.turned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.turned
/-- info: 'Cleap.Tests.REP171.same_presence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.same_presence
/-- info: 'Cleap.Tests.REP171.spoilt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.spoilt
/-- info: 'Cleap.Tests.REP171.four_rows' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP171.four_rows
