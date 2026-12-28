import Cleap.Bridge.REP93Support
import Cleap.Bridge.REP138Slots

/-!
# Cleap.Tests.REP138Three: three words from their parts and an assignment (step REP138)

doc/TASK-LEAN-AFTER-1258.md; results in doc/reports/REPORT-REP138.md. This module uses `Cleap.Bridge.REP138Slots` as another
study would.

* **`seven`** (an importing client): seven fields, triples that agree, and an assignment. There are three words.
* `none_varies`, `one_class`, `two_classes`, `three_classes`: the words are computed from their parts, with three, two or no
  equal words among them.
* **`nowhere`**: a field that no word has.
* **`wrong_slots`**: an assignment with one slot too few is refused, and what `glue₃` makes of it has other parts.
* **`swaps_none`**: the review's example has no assignment, so there are no three words.
* **`three_not`**: with three fields the theorem is false.
-/

namespace Cleap.Tests.REP138

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.ThreeExtra
open Cleap.Trace.Obs.FieldsEnv.Support (sameBag sameBag_iff)

attribute [-instance] Fin.instLinearOrderPackage

/-- All fields. -/
abbrev all (n : Nat) : List (Fin n) := List.finRange n

/-- Three words for each of `n` fields. -/
abbrev Triples (n : Nat) : Type := Fin n → List (List (Fin n))

/-- **Seven fields**: triples that agree and have an assignment come from three words. -/
theorem seven {P : Triples 7} (h : Parts₃ P (all 7)) {f : Fin 7 × Fin 7 → Fin 3} (hf : Assigned P (all 7) f) :
    ∃ u v w : List (Fin 7), (u.Nodup ∧ v.Nodup ∧ w.Nodup) ∧
      ∀ m, [without m u, without m v, without m w].Perm (P m) := by
  have hn := List.nodup_finRange 7
  have h₄ : 4 ≤ (all 7).length := by decide
  have d := (glue₃_nodup hn h₄ h hf).2
  exact ⟨_, _, _, ⟨(d _ (.head _)).1, (d _ (.tail _ (.head _))).1, (d _ (.tail _ (.tail _ (.head _)))).1⟩,
    fun m => glue₃_fits hn h₄ h hf m (List.mem_finRange m)⟩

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

/-- Three words, as they are glued from their parts. -/
def again {n : Nat} (us : List (List (Fin n))) : List (List (Fin n)) := glue₃ (parts us) (all n) (slotOf us)

/-- Words over the fields. -/
theorem parts_glued {n : Nat} {us : List (List (Fin n))} (h₃ : us.length = 3) (hd : ∀ w ∈ us, w.Nodup) :
    Glued₃ us (parts us) (all n) := ⟨h₃, hd, fun _ _ x _ => List.mem_finRange x, fun _ _ => .refl _⟩

/-! ## No class, one, two and three -/

/-- **Nothing varies**: the word is there three times. -/
theorem none_varies : again [all 7, all 7, all 7] = [all 7, all 7, all 7] := by decide +kernel

/-- **One class**: two slots get the same word. -/
theorem one_class : again [all 7, all 7, [6, 4, 2, 0]] = [all 7, all 7, [6, 4, 2, 0]] := by decide +kernel

/-- **Two classes**: the third slot gets the word that is never odd. -/
theorem two_classes : let us := [[1, 0, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], all 7]
    again us = us ∧ (∀ m, ∀ q ∈ pairs (all 7), Sees m q → Meets (parts us m) q q → slotOf us q ≠ 2) := by decide +kernel

/-- **Three classes**, with an empty word. -/
theorem three_classes : let us : List (List (Fin 7)) := [[], [5, 6, 0, 2], [6, 1, 3, 5, 4]]
    again us = us ∧ [0, 1, 2].all (fun i => decide (∃ q ∈ pairs (all 7), Meets us q q ∧ slotOf us q = i)) = true := by
  decide +kernel

/-- **The slots can be exchanged.** The words then come in another order. -/
theorem other_order : let us := [[1, 0, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], all 7]
    glue₃ (parts us) (all 7) (fun q => if slotOf us q = 0 then 2 else 0) =
      [[0, 1, 2, 3, 4, 6, 5], all 7, [1, 0, 2, 3, 4, 5, 6]] := by decide +kernel

/-! ## A field that is nowhere -/

/-- **No word has the field `3`.** Its questions don't vary, and the words are found without it. -/
theorem nowhere : let us : List (List (Fin 7)) := [[0, 1, 2, 4, 5, 6], [2, 1, 0, 4], [6, 5]]
    again us = us ∧ ∀ w ∈ again us, 3 ∉ w := by decide +kernel

/-! ## A wrong assignment -/

/-- **One slot for two classes** is no assignment, and the words that it gives have other parts. -/
theorem wrong_slots : let P := parts [[1, 0, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], all 7]
    Parts₃ P (all 7) ∧ ¬ Assigned P (all 7) (fun _ => 0) ∧
      glue₃ P (all 7) (fun _ => 0) = [[0, 1, 2, 3, 4, 6, 5], all 7, all 7] ∧
      sameBag ((glue₃ P (all 7) fun _ => 0).map (without 2)) (P 2) = false := by
  refine ⟨parts_iff.mpr (by decide +kernel), fun h => ?_, by decide +kernel⟩
  exact absurd ((h 2 (List.mem_finRange 2) (0, 1) (5, 6) (by decide) (by decide) (by decide +kernel) (by decide +kernel)).mpr rfl)
    (by decide +kernel)

/-! ## The review's example -/

/-- Four words with two neighbours exchanged, and for each field the three that are left when the increasing word is taken
out once. -/
def swaps : Triples 7 := fun m =>
  ([[1, 0, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 6, 5]].map (without m)).erase
    (without m (all 7))

/-- **The triples agree.** -/
theorem swaps_agree : Parts₃ swaps (all 7) := parts_iff.mpr (by decide +kernel)

/-- **There is no assignment**: four exchanges, and no two of them in one word. -/
theorem swaps_slots (f : Fin 7 × Fin 7 → Fin 3) : ¬ Assigned swaps (all 7) f := by
  intro h
  have apart : ∀ m q r, Sees m q → Sees m r → Meets (swaps m) q q → Meets (swaps m) r r → ¬ Meets (swaps m) q r →
      f q ≠ f r := fun m q r sq sr hq hr no e => no ((h m (List.mem_finRange m) q r sq sr hq hr).mpr e)
  have h₁ := apart 3 (0, 1) (1, 2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₂ := apart 2 (0, 1) (3, 4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₃ := apart 2 (0, 1) (5, 6) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₄ := apart 0 (1, 2) (3, 4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₅ := apart 0 (1, 2) (5, 6) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₆ := apart 0 (3, 4) (5, 6) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  omega

/-- **So there are no three words**, although the triples agree. -/
theorem swaps_none : ¬ ∃ us, Glued₃ us swaps (all 7) := fun h =>
  have ⟨_, f, hf⟩ := (glued_iff (List.nodup_finRange 7) (by decide)).mp h
  swaps_slots f hf

/-! ## Three fields are too few -/

/-- `1` before `2`, `2` before `0`, `0` before `1`, each three times. -/
def round : Triples 3 := fun m => List.replicate 3 (if m = 0 then [1, 2] else if m = 1 then [2, 0] else [0, 1])

/-- **The triples agree and nothing varies**, so each choice of slots is an assignment. But no word has these parts. -/
theorem three_not : Parts₃ round (all 3) ∧ (∀ f, Assigned round (all 3) f) ∧ ¬ ∃ us, Glued₃ us round (all 3) := by
  refine ⟨parts_iff.mpr (by decide +kernel), fun f m hm q r sq sr hq hr => ?_, fun ⟨us, h⟩ => ?_⟩
  · have no : ∀ m : Fin 3, ∀ q ∈ pairs (all 3), ¬ Meets (round m) q q := by decide +kernel
    exact (no m q (mem_pairs.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩) hq).elim
  · have three := h.three
    match us, three with
    | u :: _, _ =>
      have at_ : ∀ m, without m u ∈ round m := fun m =>
        (h.fits m (List.mem_finRange m)).mem_iff.mp (List.mem_map_of_mem List.mem_cons_self)
      have e₀ : without 0 u = [1, 2] := List.eq_of_mem_replicate (at_ 0)
      have e₁ : without 1 u = [2, 0] := List.eq_of_mem_replicate (at_ 1)
      have e₂ : without 2 u = [0, 1] := List.eq_of_mem_replicate (at_ 2)
      match u with
      | [] => cases e₀
      | 0 :: l => cases e₁
      | 1 :: l => cases e₂
      | 2 :: l => cases e₀

end Cleap.Tests.REP138

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.says_without' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.says_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.says_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.says_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.count_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.count_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.most_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.most_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.meets_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.meets_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.meets_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.meets_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.odd_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.odd_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.same_of_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.same_of_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.odd_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.odd_unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.odd_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.odd_apart
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.two_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.two_fields
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.one_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.one_field
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.mem_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.mem_keep
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.keep_says' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.keep_says
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.keep_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.keep_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.eq_of_says' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.eq_of_says
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.mem_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.mem_pairs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.label_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.label_some
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.label_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.label_there
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.fill
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.orders_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.orders_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.placed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.placed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.mem_slots' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.mem_slots
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_fits
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.want_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.want_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.part_parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.glue₃_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.glue₃_fits
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.glue₃_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.glue₃_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.Glued₃.parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.Glued₃.parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.slotOf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.slotOf_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.Glued₃.assigned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.Glued₃.assigned
/-- info: 'Cleap.Trace.Obs.FieldsEnv.ThreeExtra.glued_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.ThreeExtra.glued_iff
/-- info: 'Cleap.Tests.REP138.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.seven
/-- info: 'Cleap.Tests.REP138.parts_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.parts_iff
/-- info: 'Cleap.Tests.REP138.parts_glued' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.parts_glued
/-- info: 'Cleap.Tests.REP138.none_varies' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.none_varies
/-- info: 'Cleap.Tests.REP138.one_class' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.one_class
/-- info: 'Cleap.Tests.REP138.two_classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.two_classes
/-- info: 'Cleap.Tests.REP138.three_classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.three_classes
/-- info: 'Cleap.Tests.REP138.other_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.other_order
/-- info: 'Cleap.Tests.REP138.nowhere' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.nowhere
/-- info: 'Cleap.Tests.REP138.wrong_slots' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.wrong_slots
/-- info: 'Cleap.Tests.REP138.swaps_agree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.swaps_agree
/-- info: 'Cleap.Tests.REP138.swaps_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.swaps_slots
/-- info: 'Cleap.Tests.REP138.swaps_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.swaps_none
/-- info: 'Cleap.Tests.REP138.three_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP138.three_not
