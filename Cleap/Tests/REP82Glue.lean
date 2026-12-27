import Cleap.Bridge.REP82Pairs

/-!
# Cleap.Tests.REP82Glue: two lists from pairs without an order (step REP82)

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP82.md. This module uses `Cleap.Bridge.REP82Pairs` as
another study would.

* **`seven`** (an importing client): pairs over seven fields that agree come from two lists, and from no others.
* `equal`, `order`, `support`, `mixed`: the lists computed, from pairs in a scrambled order. The two are equal; they
  differ in the order of two fields only; in one field only; in all.
* `collide`, `anchors`: two different lists that are the same without some field, and what the last step is needed for.
* **`six_agree`, `six_none`**: six fields are too few. The pairs agree, and no list fits all six.
* `four_two`: for four fields two different pairs have the same parts, so five in `pair_unique` can't be made less.
* `spoilt`: one entry changed, and the pairs don't agree any more.
-/

namespace Cleap.Tests.REP82Glue

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.TwoExtra
open Cleap.Trace.Obs.FieldsEnv.Extra (without_comm)

attribute [-instance] Fin.instLinearOrderPackage

/-- All fields. -/
abbrev all (n : Nat) : List (Fin n) := List.finRange n

/-- Lists over `n` fields. -/
abbrev Two (n : Nat) : Type := List (Fin n) × List (Fin n)

/-- Seven fields, and pairs that agree. -/
theorem seven (P : Fin 7 → Two 7) : Parts₂ P (all 7) ↔ ∃ u : Two 7,
    (u.1.Nodup ∧ ∀ x ∈ u.1, x ∈ all 7) ∧ (u.2.Nodup ∧ ∀ x ∈ u.2, x ∈ all 7) ∧
      (∀ m ∈ all 7, Same₂ (both (without m) u) (P m)) ∧
      ∀ v : Two 7, (∀ m ∈ all 7, Same₂ (both (without m) v) (P m)) → Same₂ v u :=
  pairs_iff (List.nodup_finRange 7) (by decide)

/-! ## Lists computed -/

/-- The parts of two lists, every other pair the other way round. -/
def scrambled {n : Nat} (u : Two n) (m : Fin n) : Two n :=
  if m.val % 2 = 0 then both (without m) u else (both (without m) u).swap

/-- Equal entries: both lists come out. -/
theorem equal : glue₂ (scrambled ([3, 0, 5], [3, 0, 5])) (all 7) = ([3, 0, 5], [3, 0, 5]) := by decide +kernel

/-- The same fields, and only the order of `0` and `1` tells the lists apart. -/
abbrev near : Two 7 := ([0, 1, 2, 3, 4, 5, 6], [1, 0, 2, 3, 4, 5, 6])

theorem order : glue₂ (scrambled near) (all 7) = near := by decide +kernel

/-- Only the field `3` tells the lists apart, and one of them is empty. -/
theorem support : glue₂ (scrambled ([], [3])) (all 7) = (([], [3]) : Two 7) := by decide +kernel

/-- Lists that differ in everything. -/
theorem mixed : Same₂ (glue₂ (scrambled ([6, 2, 4, 0], [1, 0, 6, 5, 3])) (all 7)) ([6, 2, 4, 0], [1, 0, 6, 5, 3]) := by
  decide +kernel

/-- **A collision after one deletion**: without `0`, and without `1`, the two lists of `near` are the same. -/
theorem collide : near.1 ≠ near.2 ∧ ∀ m ∈ all 7, without m near.1 = without m near.2 ↔ m = 0 ∨ m = 1 := by
  decide +kernel

/-- Two lists that differ in the order of `1` and `2`, and in more. -/
abbrev far : Two 7 := ([0, 1, 2, 3], [2, 1])

/-- **The fields of the clue are checked by themselves**: the clue is what the pair of `0` says about `1` and `2`. So
it doesn't help with the pair of `1`. That one is given the wrong way round, and it comes out right. -/
theorem anchors : let P := fun m : Fin 7 => if m = 1 then (both (without m) far).swap else both (without m) far
    clue P (all 7) = some (0, 1, 2) ∧ P 1 ≠ both (without 1) far ∧ orient P (all 7) 1 = both (without 1) far := by
  decide +kernel

/-! ## Too few fields -/

/-- The pairs of the note. In the order `0 1`, `2 3`, `4 5` the block with the missing field has one member left, and
the other two are turned against each other. -/
def six : Fin 6 → Two 6
  | 0 => ([1, 2, 3, 5, 4], [1, 3, 2, 4, 5])
  | 1 => ([0, 2, 3, 5, 4], [0, 3, 2, 4, 5])
  | 2 => ([0, 1, 3, 5, 4], [1, 0, 3, 4, 5])
  | 3 => ([0, 1, 2, 5, 4], [1, 0, 2, 4, 5])
  | 4 => ([0, 1, 3, 2, 5], [1, 0, 2, 3, 5])
  | 5 => ([0, 1, 3, 2, 4], [1, 0, 2, 3, 4])

/-- They agree on all that two of them share. -/
theorem six_agree : Parts₂ six (all 6) where
  nodup := by decide +kernel
  over := by decide +kernel
  agree := by decide +kernel

/-- **No list fits all six**, so no pair does. Three of them are enough to see it. -/
theorem six_none (w : List (Fin 6)) : ¬ ∀ m ∈ all 6, without m w = (six m).1 ∨ without m w = (six m).2 := by
  intro h
  have key : ∀ i ∈ [(six 0).1, (six 0).2], ∀ j ∈ [(six 2).1, (six 2).2], ∀ k ∈ [(six 4).1, (six 4).2],
      ¬ (without 2 i = without 0 j ∧ without 4 i = without 0 k ∧ without 4 j = without 2 k) := by decide +kernel
  have one : ∀ m, without m w ∈ [(six m).1, (six m).2] := fun m => by
    rcases h m (List.mem_finRange m) with e | e <;> rw [e]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact key _ (one 0) _ (one 2) _ (one 4) ⟨without_comm .., without_comm .., without_comm ..⟩

/-- So seven in `glue₂_fits` can't be made less. -/
theorem six_no_pair : Parts₂ six (all 6) ∧ ¬ ∃ u : Two 6, ∀ m ∈ all 6, Same₂ (both (without m) u) (six m) :=
  ⟨six_agree, fun ⟨u, h⟩ => six_none u.1 fun m hm =>
    (h m hm).imp (fun e => congrArg Prod.fst e) fun e => congrArg Prod.fst e⟩

/-- **Four fields leave two answers**, so five in `pair_unique` can't be made less. -/
theorem four_two : let u : Two 4 := ([0, 1, 2, 3], [1, 0, 3, 2])
    let v : Two 4 := ([0, 1, 3, 2], [1, 0, 2, 3])
    (∀ m ∈ all 4, Same₂ (both (without m) u) (both (without m) v)) ∧ ¬ Same₂ u v := by decide +kernel

/-- One entry changed: the pairs of `1` and `2` don't agree on what they share. -/
theorem spoilt : let P := fun m : Fin 7 => if m = 2 then both (without m) ([0, 1, 3], [1, 0]) else both (without m) near
    ¬ Parts₂ P (all 7) := fun h =>
  absurd (h.agree 1 (List.mem_finRange 1) 2 (List.mem_finRange 2) (by decide)) (by decide +kernel)

/-- info: 'Cleap.Trace.Obs.FieldsEnv.TwoExtra.pairs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairs_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.TwoExtra.pair_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pair_unique
/-- info: 'Cleap.Tests.REP82Glue.six_no_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms six_no_pair

end Cleap.Tests.REP82Glue
