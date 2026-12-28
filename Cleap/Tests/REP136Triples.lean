import Cleap.Bridge.REP136Swaps
import Cleap.Tests.REP82Glue

/-!
# Cleap.Tests.REP136Triples: seven triples that agree and come from no three words (step REP136)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP136"; results in doc/reports/REPORT-REP136.md. This module uses
`Cleap.Bridge.REP136Swaps` as another study would.

* **`triples_agree`, `triples_none`**: the review's example. `triples_word`: not even one word has all its parts there.
* `others`, `eight`, `six_is`: the other choices of four pairs, eight fields, and the example of step REP82 for two
  words, which is the same construction with three pairs. `four_glues`: with two pairs it fails.
* `nine`: four pairs don't reach nine fields.
* `again`: triples with repeated words that do come from three words.
* `spoilt`: one word changed, and which overlaps fail.
* `absent`, `presence`: what the presence of a field is needed for.
-/

namespace Cleap.Tests.REP136Triples

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Swapped
open Cleap.Trace.Obs.FieldsEnv.Extra (without_comm)
open Cleap.Tests.REP82Glue (all six)

attribute [-instance] Fin.instLinearOrderPackage

/-- The increasing word with the two fields of the pair exchanged. -/
def turn {n : Nat} (p : Fin n × Fin n) : List (Fin n) :=
  (all n).map fun x => if x = p.1 then p.2 else if x = p.2 then p.1 else x

/-- The conditions of the two theorems, for the increasing word. The kernel checks them for each list of pairs. -/
structure Example (n : Nat) (ps : List (Fin n × Fin n)) : Prop where
  swaps : Swaps (all n) ps turn (all n)
  cover : ∀ m ∈ all n, ∃ p ∈ ps, m = p.1 ∨ m = p.2
  words : ∀ p ∈ ps, (turn p).Nodup ∧ ∀ x ∈ turn p, x ∈ all n
  some_field : all n ≠ []

theorem Example.agree {n : Nat} {ps : List (Fin n × Fin n)} (h : Example n ps) :
    Parts (left (all n) ps turn) (all n) := swaps_parts h.swaps h.cover h.words

theorem Example.none {n : Nat} {ps : List (Fin n × Fin n)} (h : Example n ps) (g : List (List (Fin n))) :
    ¬ Glues g (left (all n) ps turn) (all n) := swaps_none h.swaps h.cover h.some_field g

/-! ## The review's example -/

/-- The four pairs of neighbours. They have all seven fields, and `1` twice. -/
abbrev four : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (3, 4), (5, 6)]

/-- **The seven triples.** -/
def triples : Fin 7 → List (List (Fin 7))
  | 0 => [[2, 1, 3, 4, 5, 6], [1, 2, 4, 3, 5, 6], [1, 2, 3, 4, 6, 5]]
  | 1 => [[0, 2, 3, 4, 5, 6], [0, 2, 4, 3, 5, 6], [0, 2, 3, 4, 6, 5]]
  | 2 => [[1, 0, 3, 4, 5, 6], [0, 1, 4, 3, 5, 6], [0, 1, 3, 4, 6, 5]]
  | 3 => [[1, 0, 2, 4, 5, 6], [0, 2, 1, 4, 5, 6], [0, 1, 2, 4, 6, 5]]
  | 4 => [[1, 0, 2, 3, 5, 6], [0, 2, 1, 3, 5, 6], [0, 1, 2, 3, 6, 5]]
  | 5 => [[1, 0, 2, 3, 4, 6], [0, 2, 1, 3, 4, 6], [0, 1, 2, 4, 3, 6]]
  | 6 => [[1, 0, 2, 3, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 4, 3, 5]]

/-- They are the four turned words, less the increasing one, without each field. -/
theorem triples_are : ∀ m, triples m = left (all 7) four turn m := by decide +kernel

theorem four_example : Example 7 four := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **They agree on all 21 overlaps**, each word as often. -/
theorem triples_agree : Parts triples (all 7) := funext triples_are ▸ four_example.agree

/-- **They come from no three words**, and from no other number of words. -/
theorem triples_none (g : List (List (Fin 7))) : ¬ Glues g triples (all 7) :=
  funext triples_are ▸ four_example.none g

/-- The overlaps once more, computed one by one, without the theorem. -/
theorem triples_overlaps : ∀ i ∈ all 7, ∀ j ∈ all 7, i ≠ j →
    ((triples i).map (without j)).Perm ((triples j).map (without i)) := by decide +kernel

/-- **Not even one word has all its parts in them.** The parts for four of the fields are enough to see it. -/
theorem triples_word (w : List (Fin 7)) : ¬ ∀ m ∈ all 7, without m w ∈ triples m := by
  intro h
  have key : ∀ a ∈ triples 0, ∀ b ∈ triples 2, without 2 a = without 0 b → ∀ c ∈ triples 3,
      without 3 a = without 0 c → without 3 b = without 2 c → ∀ d ∈ triples 5,
      ¬ (without 5 a = without 0 d ∧ without 5 b = without 2 d ∧ without 5 c = without 3 d) := by decide +kernel
  have at' := fun m => h m (List.mem_finRange m)
  exact key _ (at' 0) _ (at' 2) (without_comm ..) _ (at' 3) (without_comm ..) (without_comm ..) _ (at' 5)
    ⟨without_comm .., without_comm .., without_comm ..⟩

/-! ## The same construction for other numbers -/

/-- The two other choices of four pairs of neighbours that have all seven fields. -/
theorem others : Example 7 [(0, 1), (2, 3), (3, 4), (5, 6)] ∧ Example 7 [(0, 1), (2, 3), (4, 5), (5, 6)] := by
  constructor <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Eight fields don't help** three words: four pairs still have all of them. -/
theorem eight : Example 8 [(0, 1), (2, 3), (4, 5), (6, 7)] := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Four pairs can't have nine fields**, so this construction ends there. -/
theorem nine (ps : List (Fin 9 × Fin 9)) (h : ps.length = 4) :
    ¬ ∀ m ∈ all 9, ∃ p ∈ ps, m = p.1 ∨ m = p.2 := fun hc => by
  have := cover_length hc (List.nodup_finRange 9)
  rw [List.length_finRange, h] at this
  exact absurd this (by decide)

/-- **The example of step REP82** for two words and six fields is this one with three pairs. -/
theorem six_example : Example 6 [(0, 1), (2, 3), (4, 5)] := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel
theorem six_is : ∀ m, (left (all 6) [(0, 1), (2, 3), (4, 5)] turn m).Perm [(six m).1, (six m).2] := by
  decide +kernel

/-- **With two pairs and four fields it fails**: no field is left to see both pairs together, and one word with both of
them turned has these parts. -/
theorem four_glues : Glues [[1, 0, 3, 2]] (left (all 4) [(0, 1), (2, 3)] turn) (all 4) ∧
    ¬ Example 4 [(0, 1), (2, 3)] := by
  have g : Glues [[1, 0, 3, 2]] (left (all 4) [(0, 1), (2, 3)] turn) (all 4) := by decide +kernel
  exact ⟨g, fun h => h.none _ g⟩

/-! ## Triples that do come from three words -/

/-- Two words, one of them twice. They differ in the order of `0` and `1`. -/
abbrev twice : List (List (Fin 7)) := [all 7, turn (0, 1), all 7]

/-- **Repeated words**: the parts of `twice`, given in another order for each field. Without `0`, and without `1`, all
three words are the same. Without the other fields one word is there twice. -/
def again (m : Fin 7) : List (List (Fin 7)) :=
  if m.val % 2 = 0 then twice.map (without m) else (twice.map (without m)).reverse

theorem again_glues : Glues twice again (all 7) ∧ Parts again (all 7) := by
  have g : Glues twice again (all 7) := by decide +kernel
  exact ⟨g, g.parts (by decide +kernel)⟩
theorem again_counts : ∀ m ∈ all 7, (again m).count (without m (all 7)) = if m = 0 ∨ m = 1 then 3 else 2 := by
  decide +kernel

/-- Multiplicities count: with the other word twice the overlaps with other fields fail. -/
theorem again_spoilt : ¬ Parts (fun m => if m = 2 then [all 7, turn (0, 1), turn (0, 1)].map (without m) else again m)
    (all 7) := fun h =>
  absurd (h.agree 2 (List.mem_finRange 2) 3 (List.mem_finRange 3) (by decide)) (by decide +kernel)

/-! ## A wrong overlap -/

/-- In the part for `0` the word with `5` and `6` turned is replaced by the increasing one. -/
def spoilt (m : Fin 7) : List (List (Fin 7)) :=
  if m = 0 then [[2, 1, 3, 4, 5, 6], [1, 2, 4, 3, 5, 6], [1, 2, 3, 4, 5, 6]] else triples m

/-- **It fails with every field but `5` and `6`**: without one of these the two words are the same. -/
theorem spoilt_overlaps : ∀ i ∈ all 7, ∀ j ∈ all 7, i.val < j.val →
    (¬ ((spoilt i).map (without j)).Perm ((spoilt j).map (without i)) ↔ i = 0 ∧ j ≠ 5 ∧ j ≠ 6) := by decide +kernel
theorem spoilt_parts : ¬ Parts spoilt (all 7) := fun h =>
  absurd (h.agree 0 (List.mem_finRange 0) 1 (List.mem_finRange 1) (by decide)) (by decide +kernel)

/-! ## Presence -/

/-- **A field that the first word doesn't have**: erasing it changes nothing, so no turned word becomes the first one,
and there is nothing to take out. Here the field is `6`, and the three pairs have the others. -/
theorem absent : let w : List (Fin 7) := [0, 1, 2, 3, 4, 5]
    let s := fun p : Fin 7 × Fin 7 => w.map fun x => if x = p.1 then p.2 else if x = p.2 then p.1 else x
    ∀ m ∈ all 7, without m w ∈ ([(0, 1), (2, 3), (4, 5)].map s).map (without m) ↔ m ≠ 6 := by decide +kernel

/-- In general: under the conditions of the example every field is in the first word. -/
theorem present {n : Nat} {w : List (Fin n)} {ps : List (Fin n × Fin n)} {s : Fin n × Fin n → List (Fin n)}
    (h : Swaps w ps s (all n)) (hc : ∀ m ∈ all n, ∃ p ∈ ps, m = p.1 ∨ m = p.2) (m : Fin n) : m ∈ w :=
  cover_present h hc m (List.mem_finRange m)

/-- **The order alone doesn't give a word**: `[3]` and `[]` have no two fields in any order, and their parts differ. So
a construction of three words has to ask which fields are there. The proof that there are none doesn't ask. -/
theorem presence : (∀ x y : Fin 7, x ≠ y → ∀ w ∈ [[3], []], ¬ Turned (x, y) w) ∧
    (∀ m ∈ all 7, m ≠ 3 → ¬ ([[3], [], []].map (without m)).Perm ([[], [], []].map (without m))) := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Swapped.less_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms less_parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Swapped.swaps_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swaps_parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Swapped.swaps_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swaps_none
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Swapped.cover_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cover_length
/-- info: 'Cleap.Tests.REP136Triples.triples_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms triples_none
/-- info: 'Cleap.Tests.REP136Triples.triples_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms triples_word

end Cleap.Tests.REP136Triples
