import Cleap.Bridge.REP81Pairs
import Cleap.Bridge.REP93Support
import Cleap.Bridge.REP137Minority

/-!
# Cleap.Tests.REP137Classes: classes of questions about three words (step REP137)

doc/TASK-LEAN-AFTER-1258.md; results in doc/reports/REPORT-REP137.md. This module uses `Cleap.Bridge.REP137Minority` as another
study would.

* **`seven`** (an importing client): seven fields, triples that agree. Either four questions from different classes use all
  fields, or the questions that vary have three slots.
* **`of_spare`**: a table with three tails too many gives such triples (step REP81).
* **`swaps_agree`, `swaps_four`**: the review's example. The triples agree, and there are four classes.
* `twice`: two of the three words are equal. All questions that vary are in one class.
* `absent`: a field that one word lacks. That it is there, and that it comes before another field, have the same odd word.
* **`six_agree`, `six_not`**: with six fields the relation isn't transitive.
* `spoilt`: one entry changed, and the triples don't agree.
-/

namespace Cleap.Tests.REP137

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Minority
open Cleap.Trace.Obs.FieldsEnv.Support (sameBag sameBag_iff)

attribute [-instance] Fin.instLinearOrderPackage

/-- All fields. -/
abbrev all (n : Nat) : List (Fin n) := List.finRange n

/-- Three words for each of `n` fields. -/
abbrev Triples (n : Nat) : Type := Fin n → List (List (Fin n))

/-- **Seven fields**: either there are four classes, and then any four questions from them use all fields, or three slots are
enough. -/
theorem seven {P : Triples 7} (h : Parts₃ P (all 7)) :
    (∃ q₁ q₂ q₃ q₄, Four P (all 7) q₁ q₂ q₃ q₄) ∧ (∀ q₁ q₂ q₃ q₄, Four P (all 7) q₁ q₂ q₃ q₄ →
      ∀ x : Fin 7, ∃ q ∈ [q₁, q₂, q₃, q₄], x = q.1 ∨ x = q.2) ∨ Slots P (all 7) (slot P (all 7)) := by
  have hn := List.nodup_finRange 7
  have h₇ : 7 ≤ (all 7).length := by decide
  by_cases c : ∃ q₁ ∈ varying P (all 7), ∃ q₂ ∈ varying P (all 7), ∃ q₃ ∈ varying P (all 7), ∃ q₄ ∈ varying P (all 7),
      [q₁, q₂, q₃, q₄].Pairwise fun q r => ¬ Linked P (all 7) q r
  · obtain ⟨q₁, h₁, q₂, h₂, q₃, h₃, q₄, h₄, hp⟩ := c
    refine .inl ⟨⟨q₁, q₂, q₃, q₄, fun q hq => (mem_varying h).mp ?_, hp⟩, fun _ _ _ _ F x =>
      four_cover h F x (List.mem_finRange x)⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h₁
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h₂
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h₃
    · exact List.mem_singleton.mp hq ▸ h₄
  · refine .inr (slots_of h hn h₇ fun q₁ q₂ q₃ q₄ F => c ?_)
    have mem {q : Fin 7 × Fin 7} (hq : q ∈ [q₁, q₂, q₃, q₄]) := (mem_varying h).mpr (F.varies q hq)
    exact ⟨q₁, mem (.head _), q₂, mem (.tail _ (.head _)), q₃, mem (.tail _ (.tail _ (.head _))), q₄,
      mem (.tail _ (.tail _ (.tail _ (.head _)))), F.apart⟩

/-- **The spare lists of a table with three tails too many** are such triples, for any fields. -/
theorem of_spare {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} (hn : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (h : Passes ws (wanted xs) xs) (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (hl : ws.length = low xs.length + 3) :
    Parts₃ (Extra.spare ws xs) xs := by
  have from_tail : ∀ m ∈ xs, ∀ v ∈ Extra.spare ws xs m, ∃ w ∈ ws, without m w = v := fun m hm v hv =>
    List.mem_map.mp ((Extra.spare_perm hn h hm).mem_iff.mpr (List.mem_append_right _ hv))
  refine ⟨fun m hm => (Nat.add_left_cancel (hl.symm.trans (Extra.spare_length hn h₂ h hm))).symm, fun m hm v hv => ?_,
    fun m hm v hv x hx => ?_, fun i hi j hj e => Extra.compatible hn h hi hj e.symm⟩
  · obtain ⟨w, hw, rfl⟩ := from_tail m hm v hv
    exact (clean w hw).1.sublist List.filter_sublist
  · obtain ⟨w, hw, rfl⟩ := from_tail m hm v hv
    exact ⟨(clean w hw).2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩

/-! ## The triples of some words -/

/-- The parts of three words. -/
def parts {n : Nat} (us : List (List (Fin n))) : Triples n := fun m => us.map (without m)

/-- Whether triples agree, as a test. -/
def Agree {n : Nat} (P : Triples n) : Prop := (∀ m, (P m).length = 3 ∧ ∀ w ∈ P m, w.Nodup ∧ ∀ x ∈ w, x ≠ m) ∧
  ∀ i j, i ≠ j → sameBag ((P i).map (without j)) ((P j).map (without i)) = true

instance {n : Nat} (P : Triples n) : Decidable (Agree P) := inferInstanceAs (Decidable (_ ∧ _))

theorem parts_iff {n : Nat} {P : Triples n} : Parts₃ P (all n) ↔ Agree P :=
  ⟨fun h => ⟨fun m => have hm := List.mem_finRange m
      ⟨h.three m hm, fun w hw => ⟨h.nodup m hm w hw, fun x hx => (h.over m hm w hw x hx).2⟩⟩,
    fun i j e => sameBag_iff.mpr (h.agree i (List.mem_finRange i) j (List.mem_finRange j) e)⟩,
  fun h => ⟨fun m _ => (h.1 m).1, fun m _ w hw => ((h.1 m).2 w hw).1, fun m _ w hw x hx =>
    ⟨List.mem_finRange x, ((h.1 m).2 w hw).2 x hx⟩, fun i _ j _ e => sameBag_iff.mp (h.2 i j e)⟩⟩

/-! ## The review's example -/

/-- Four words with two neighbours exchanged, and for each field the three that are left when the increasing word is taken
out once. -/
def swaps : Triples 7 := fun m =>
  ([[1, 0, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 6, 5]].map (without m)).erase
    (without m (all 7))

/-- **The triples agree.** -/
theorem swaps_agree : Parts₃ swaps (all 7) := parts_iff.mpr (by decide +kernel)

/-- **There are four classes**, one for each exchange. -/
theorem swaps_four : Four swaps (all 7) (0, 1) (1, 2) (3, 4) (5, 6) := ⟨by decide +kernel, by decide +kernel⟩

/-- So three slots aren't enough, whichever they are. -/
theorem swaps_slots (f : Fin 7 × Fin 7 → Fin 3) : ¬ Slots swaps (all 7) f := fun S => no_four S swaps_four

/-! ## Repeated words and absent fields -/

/-- **Two of the words are equal.** All questions that vary have the third word as their odd one. -/
theorem twice : let P := parts [all 7, all 7, [6, 4, 2, 0]]
    Parts₃ P (all 7) ∧ (varying P (all 7)).length = 30 ∧
      ∀ q ∈ varying P (all 7), ∀ r ∈ varying P (all 7), Linked P (all 7) q r := by
  exact ⟨parts_iff.mpr (by decide +kernel), by decide +kernel⟩

/-- **The field `0` is absent in the first word.** The question for it and its comparison with `1` have this word as the odd one.
The comparison of `2` with `3` has the second. The other comparison of `0` and `1` doesn't vary: the answer is no. -/
theorem absent : let P := parts [[1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6], all 7]
    Parts₃ P (all 7) ∧ Linked P (all 7) (0, 0) (0, 1) ∧ ¬ Linked P (all 7) (0, 0) (2, 3) ∧ Varies P (all 7) (2, 3) ∧
      ¬ Varies P (all 7) (1, 0) := by
  exact ⟨parts_iff.mpr (by decide +kernel), by decide +kernel⟩

/-- Three equal words: nothing varies. -/
theorem constant : varying (parts [all 7, all 7, all 7]) (all 7) = [] := by decide +kernel

/-! ## Six fields are too few -/

/-- Without `0` or `1` one word has the other two exchanges. Without `4` or `5` too. Without `2` or `3` two words have one
each. -/
def six : Triples 6 := fun m =>
  (if m = 2 ∨ m = 3 then [[1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 5, 4], all 6] else [[1, 0, 3, 2, 5, 4], all 6, all 6]).map (without m)

theorem six_agree : Parts₃ six (all 6) := parts_iff.mpr (by decide +kernel)

/-- **The relation isn't transitive** for these triples. -/
theorem six_not : Linked six (all 6) (0, 1) (2, 3) ∧ Linked six (all 6) (2, 3) (4, 5) ∧ ¬ Linked six (all 6) (0, 1) (4, 5) := by
  decide +kernel

/-! ## A spoilt entry -/

/-- The review's triples with one word for the field `0` changed. -/
def spoilt : Triples 7 := fun m => if m = 0 then [[2, 1, 3, 4, 5, 6], [1, 2, 4, 3, 5, 6], [1, 2, 3, 4, 5, 6]] else swaps m

theorem spoilt_not : ¬ Parts₃ spoilt (all 7) := fun h => absurd (parts_iff.mp h) (by decide +kernel)

end Cleap.Tests.REP137

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.says_without' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.says_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.says_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.says_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.count_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.count_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.most_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.most_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.meets_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.meets_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.meets_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.meets_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.meets_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.meets_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.odd_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.odd_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.same_of_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.same_of_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.odd_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.odd_unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.varies_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.varies_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.linked_symm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.linked_symm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.linked_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.linked_trans
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.linked_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.linked_equiv
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.four_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.four_cover
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.leaders_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.leaders_spec
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.mem_varying' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.mem_varying
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.place' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.place
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.slots_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.slots_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Minority.no_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Minority.no_four
/-- info: 'Cleap.Tests.REP137.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.seven
/-- info: 'Cleap.Tests.REP137.of_spare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.of_spare
/-- info: 'Cleap.Tests.REP137.parts_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.parts_iff
/-- info: 'Cleap.Tests.REP137.swaps_agree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.swaps_agree
/-- info: 'Cleap.Tests.REP137.swaps_four' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.swaps_four
/-- info: 'Cleap.Tests.REP137.swaps_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.swaps_slots
/-- info: 'Cleap.Tests.REP137.twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.twice
/-- info: 'Cleap.Tests.REP137.absent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.absent
/-- info: 'Cleap.Tests.REP137.constant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.constant
/-- info: 'Cleap.Tests.REP137.six_agree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.six_agree
/-- info: 'Cleap.Tests.REP137.six_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.six_not
/-- info: 'Cleap.Tests.REP137.spoilt_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP137.spoilt_not
