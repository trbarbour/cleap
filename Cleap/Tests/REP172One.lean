import Cleap.Bridge.REP172Split
import Cleap.Tests.REP138Three

/-!
# Cleap.Tests.REP172One: four words with one presence split (step REP172)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; results in doc/reports/REPORT-REP172.md. This module uses
`Cleap.Bridge.REP172Split` as another study would.

* **`seven`** (an importing client): the test for seven fields, with premises that can be computed.
* `pairs`: two words and two, with a label that is turned. `short`: one word alone, and a field that the others don't have.
* **`obstructed`**: the empty word and the triples of step REP138's example. The premises hold, one word is alone, and no four words have
  these views.
* **`two_labels`**: with only two labels the sides of the two views without one of them don't agree.
-/

namespace Cleap.Tests.REP172

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Split
open Cleap.Trace.Obs.FieldsEnv.Rest (Glues)
open Cleap.Trace.Obs.FieldsEnv.Support (sameBag sameBag_iff)

attribute [-instance] Fin.instLinearOrderPackage

/-- All fields. -/
abbrev all (n : Nat) : List (Fin n) := List.finRange n

/-- Some words for each of `n` fields. -/
abbrev Family (n : Nat) : Type := Fin n → List (List (Fin n))

/-- Whether a family of four words agrees, as a test. -/
def Agree {n : Nat} (P : Family n) : Prop := (∀ m, (P m).length = 4 ∧ ∀ w ∈ P m, w.Nodup ∧ ∀ x ∈ w, x ≠ m) ∧
  ∀ i j, i ≠ j → sameBag ((P i).map (without j)) ((P j).map (without i)) = true

instance {n : Nat} (P : Family n) : Decidable (Agree P) := inferInstanceAs (Decidable (_ ∧ _))

theorem parts_iff {n : Nat} {P : Family n} : Parts 4 P (all n) ↔ Agree P :=
  ⟨fun h => ⟨fun m => have hm := List.mem_finRange m
      ⟨h.size m hm, fun w hw => ⟨h.nodup m hm w hw, fun x hx => (h.over m hm w hw x hx).2⟩⟩,
    fun i j e => sameBag_iff.mpr (h.agree i (List.mem_finRange i) j (List.mem_finRange j) e)⟩,
  fun h => ⟨fun m _ => (h.1 m).1, fun m _ w hw => ((h.1 m).2 w hw).1, fun m _ w hw x hx =>
    ⟨List.mem_finRange x, ((h.1 m).2 w hw).2 x hx⟩, fun i _ j _ e => sameBag_iff.mp (h.2 i j e)⟩⟩

instance {n : Nat} (P : Family n) (x y : Fin n) : Decidable (Alike P (all n) x y) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- **The premises for seven fields**: three fields vary, and each that varies is cut like the first. -/
def Ready (P : Family 7) (r s z : Fin 7) : Prop := (Agree P ∧ r ≠ s ∧ r ≠ z ∧ s ≠ z) ∧
  (Varies P (all 7) r ∧ Varies P (all 7) s ∧ Varies P (all 7) z) ∧ ∀ x, Varies P (all 7) x → Alike P (all 7) r x

instance (P : Family 7) (r s z : Fin 7) : Decidable (Ready P r s z) := inferInstanceAs (Decidable (_ ∧ _))

/-- **Seven fields.** -/
theorem seven {P : Family 7} {r s z : Fin 7} (h : Ready P r s z) : (∃ us, Glues P (all 7) us) ∨
    ∃ u T, Lone P T (all 7) u ∧ ((∃ us, Glues P (all 7) us) ↔ ∃ us, Glues T (all 7) us) :=
  one_split (parts_iff.mpr h.1.1) (List.nodup_finRange 7) (by decide) (List.mem_finRange r) (List.mem_finRange s) (List.mem_finRange z)
    h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1.1 h.2.1.2.1 h.2.1.2.2 fun x _ => h.2.2 x

/-- What is left of some words. -/
def left (rs : List (List (Fin 7))) : Family 7 := fun m => rs.map (without m)

/-- **Two and two**: `0` and `1` are in the first two words, `2` in the others. So `2` is a label with a turn. -/
theorem pairs : let P := left [[0, 1, 3, 4, 5, 6], [1, 0, 4, 3, 6, 5], [2, 3, 4, 6, 5], [4, 3, 2, 5, 6]]
    Ready P 0 1 2 ∧ labels P (all 7) 0 = [(0, false), (1, false), (2, true)] ∧ ∀ m,
      half P (labels P (all 7) 0) true m = [[0, 1, 3, 4, 5, 6], [1, 0, 4, 3, 6, 5]].map (without m) := by decide +kernel

/-- **One and three, and a field that the three don't have.** So the view without this field has the three words. -/
theorem short : let P := left [[0, 1, 2, 3], [4, 5, 6], [5, 4, 6], [4, 6, 5]]
    Ready P 0 1 2 ∧ ∀ m, ∀ w ∈ half P (labels P (all 7) 0) false m, 0 ∉ w := by decide +kernel

/-! ## The case that is left -/

/-- The empty word, and the triples of step REP138's example: the increasing word with two neighbours exchanged, four times, and in each
view one that has no change is taken out. -/
def empty : Family 7 := fun m => [] :: REP138.swaps m

theorem empty_ready : Ready empty 0 1 2 := by decide +kernel

/-- **The premises hold, and no four words have these views.** Without the empty word three words would be left, and there are none. -/
theorem obstructed : ¬ ∃ us, Glues empty (all 7) us := fun ⟨us, G⟩ => by
  have h := empty_ready
  have hL := labels_spec (parts_iff.mpr h.1.1) (List.nodup_finRange 7) (by decide) fun x _ => h.2.2 x
  have h₃ : Three (labels empty (all 7) 0) := fun i j => by
    have : ∀ i j : Fin 7, ∃ l ∈ labels empty (all 7) 0, i ≠ l.1 ∧ j ≠ l.1 := by decide +kernel
    exact this i j
  obtain ⟨us, g⟩ := halves_glue hL h₃ G true 0 fun i j => by
    have : ∀ i j : Fin 7, ∃ m ∈ all 7, m ≠ i ∧ m ≠ j := by decide
    exact this i j
  have e : ∀ m, half empty (labels empty (all 7) 0) true m = REP138.swaps m := by decide +kernel
  have fits (m) : (us.map (without m)).Perm (REP138.swaps m) := e m ▸ (g.gives m (List.mem_finRange m)).symm
  exact REP138.swaps_none ⟨us, (List.length_map _).symm.trans (fits 0).length_eq, fun w hw => (g.clean w hw).1,
    fun w hw => (g.clean w hw).2, fun m _ => fits m⟩

/-! ## Two labels -/

/-- Six fields, and only the presences of `0` and `1` vary. In the view without `0` the words with `1` are
`1 2 3 4 5` and `1 3 2 5 4`. In the view without `1` those with `0` are `0 3 2 4 5` and `0 2 3 5 4`. -/
def few : Family 6 := fun m =>
  if m = 1 then [[0, 3, 2, 4, 5], [0, 2, 3, 5, 4], [2, 3, 4, 5], [3, 2, 5, 4]]
  else [[0, 1, 2, 3, 4, 5], [0, 1, 3, 2, 5, 4], [3, 2, 4, 5], [2, 3, 5, 4]].map (without m)

/-- **Two labels aren't enough**: the views agree, both labels cut all views alike, and the sides don't agree. The two views share no
label. -/
theorem two_labels : Agree few ∧ Varies few (all 6) 0 ∧ Varies few (all 6) 1 ∧ (∀ x, Varies few (all 6) x → x = 0 ∨ x = 1) ∧
    Alike few (all 6) 0 1 ∧ ¬ sameBag ((half few (labels few (all 6) 0) true 0).map (without 1))
      ((half few (labels few (all 6) 0) true 1).map (without 0)) = true := by decide +kernel

end Cleap.Tests.REP172

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.unturn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.unturn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.bit_without' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.bit_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.side_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.side_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.three_labels' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.three_labels
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.half_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.half_agree
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.split
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.halves
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.glue_halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.glue_halves
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.halves_glue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.halves_glue
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.glue_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.glue_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.glue_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.glue_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.without_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.without_id
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.glue_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.glue_absent
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.mem_labels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.mem_labels
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.carry
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.spare_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.spare_field
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.bit_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.bit_turn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.labels_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.labels_spec
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.cut
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Split.one_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Split.one_split
/-- info: 'Cleap.Tests.REP172.parts_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.parts_iff
/-- info: 'Cleap.Tests.REP172.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.seven
/-- info: 'Cleap.Tests.REP172.pairs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.pairs
/-- info: 'Cleap.Tests.REP172.short' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.short
/-- info: 'Cleap.Tests.REP172.empty_ready' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.empty_ready
/-- info: 'Cleap.Tests.REP172.obstructed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.obstructed
/-- info: 'Cleap.Tests.REP172.two_labels' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP172.two_labels
