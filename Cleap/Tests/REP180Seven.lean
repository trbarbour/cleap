import Cleap.Bridge.REP180Masks
import Cleap.Tests.REP169Seven
import Cleap.Tests.REP171Two

/-!
# Cleap.Tests.REP180Seven: the masks of a table with 1,961 tails, and of views that no words give (step REP180)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; results in doc/reports/REPORT-REP180.md. This module uses
`Cleap.Bridge.REP180Masks` as another study would.

* **`of_table`** (an importing client): the spare words of a table with 1,961 tails have masks, each question has marks,
  and at most three fields tell the masks apart.
* `five_masks`, `lone_masks`: the two families of step REP171, that no four words give, have masks. `five_marks`: and
  marks. `five_joint`: two questions together have none, so the result can't be extended to two questions.
* `constant`: four words with the same fields. `collision`: two masks that become equal in a view, with their counts
  added.
* `star`: four fields aren't enough. `three_needed`: two fields don't always tell four masks apart.
* `wrong_masks`, `wrong_marks`: other masks and other marks are refused.
-/

namespace Cleap.Tests.REP180

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Masks
open Cleap.Trace.Obs.FieldsEnv.Minority (says Sees)
open Cleap.Trace.Obs.FieldsEnv.Support (sameBag sameBag_iff)
open Cleap.Tests.REP171 (Family all five lone left)

attribute [-instance] Fin.instLinearOrderPackage

/-- **A table with 1,961 tails**, as step REP169 leaves it. -/
theorem of_table {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₇ : xs.length = 7)
    (L : REP169.Left ws xs) : ∃ ms, Masks (Extra.spare ws xs) xs ms ∧ (∀ q, ∃ rs, Marks
        (Extra.spare ws xs) xs ms q rs) ∧
      ∃ T : List α, (∀ x ∈ T, x ∈ xs) ∧ (∀ d ∈ ms, ∀ e ∈ ms, bits T d = bits T e → d = e) ∧ T.length ≤ 3 ∧
        (ms.Nodup ∨ T.length ≤ 2) := by
  have P : Anchors.Parts 4 (Extra.spare ws xs) xs := ⟨L.parts.size, L.parts.nodup, L.parts.over, L.parts.agree⟩
  obtain ⟨ms, M⟩ := masks P hx (Nat.le_of_eq h₇.symm)
  exact ⟨ms, M, marks P hx (Nat.le_of_eq h₇.symm) M, M.anchors⟩

/-! ## Tests -/

/-- Whether these are the masks of a family. -/
def isMasks {n : Nat} (P : Fin n → List (List (Fin n))) (ms : List (List (Fin n))) : Bool :=
  Nat.beq ms.length 4 && ms.all (fun d => decide (mask (List.finRange n) d = d)) &&
    (List.finRange n).all fun m => sameBag ((P m).map (mask (List.finRange n))) (ms.map (without m))

theorem isMasks_iff {n : Nat} {P : Fin n → List (List (Fin n))} {ms : List (List (Fin n))} :
    isMasks P ms = true ↔ Masks P (List.finRange n) ms := by
  unfold isMasks
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨Nat.eq_of_beq_eq_true a, fun d hd => of_decide_eq_true (b d hd),
      fun m hm => sameBag_iff.mp (c m hm)⟩,
    fun ⟨a, b, c⟩ => ⟨⟨by rw [a]; rfl, fun d hd => decide_eq_true (b d hd)⟩, fun m hm => sameBag_iff.mpr
        (c m hm)⟩⟩

/-- Whether these are the marks of a question. -/
def isMarks (P : Family) (ms : List (List (Fin 7))) (q : Fin 7 × Fin 7) (rs : List (List (Fin 7) × Bool)) : Bool :=
  sameBag (rs.map Prod.fst) ms && all.all fun m => !decide (Sees m q) ||
    sameBag ((P m).map fun w => (mask all w, says q w)) (rs.map fun r => (without m r.1, r.2))

theorem isMarks_iff {P : Family} {ms : List (List (Fin 7))} {q : Fin 7 × Fin 7} {rs : List (List (Fin 7) × Bool)} :
    isMarks P ms q rs = true ↔ Marks P all ms q rs := by
  unfold isMarks
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun ⟨a, b⟩ => ⟨sameBag_iff.mp a, fun m hm s => ?_⟩, fun ⟨a, b⟩ => ⟨sameBag_iff.mpr a, fun m hm => ?_⟩⟩
  · have := b m hm
    rw [decide_eq_true s, Bool.not_true, Bool.false_or] at this
    exact sameBag_iff.mp this
  · by_cases s : Sees m q
    · rw [decide_eq_true s, Bool.not_true, Bool.false_or]; exact sameBag_iff.mpr (b m hm s)
    · rw [decide_eq_false s, Bool.not_false, Bool.true_or]

/-! ## The two families that no four words give -/

/-- The masks of `five`: three with one field missing, and all fields. The note counts 35 such choices, with sizes 6667.
-/
def fiveMasks : List (List (Fin 7)) := [[1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6], all]

/-- **Four different masks**, of a family that no four words give. -/
theorem five_masks : Masks five all fiveMasks ∧ fiveMasks.Nodup ∧ fiveMasks.map List.length = [6, 6, 6, 7] :=
  ⟨isMasks_iff.mp (by decide +kernel), by decide +kernel, by decide⟩

/-- **The masks of `lone`**: the full one twice, one without `0`, and the empty one. -/
theorem lone_masks : Masks lone all [all, all, [1, 2, 3, 4, 5, 6], []] := isMasks_iff.mp (by decide +kernel)

/-- **Both exchanges have marks by themselves**: each is in the slot with all fields. -/
theorem five_marks : Marks five all fiveMasks (4, 3) (fiveMasks.map fun d => (d, decide (d = all))) ∧
    Marks five all fiveMasks (6, 5) (fiveMasks.map fun d => (d, decide (d = all))) :=
  ⟨isMarks_iff.mp (by decide +kernel), isMarks_iff.mp (by decide +kernel)⟩

/-- **Together they have none.** The marks put both exchanges into one slot, and without `0` no word has both. -/
theorem five_joint : ((fiveMasks.map fun d => (d, decide (d = all))).countP fun r => r.2 && r.2) = 1 ∧
    ((five 0).countP fun w => says (4, 3) w && says (6, 5) w) = 0 ∧ ¬ ∃ rows, Anchors.Shows five all rows :=
  ⟨by decide +kernel, by decide +kernel, REP171.five_not⟩

/-- The masks are the only ones. -/
theorem five_only {ms : List (List (Fin 7))} (M : Masks five all ms) : ms.Perm fiveMasks :=
  masks_unique M five_masks.1 (List.nodup_finRange 7) (by decide)

/-! ## Equal masks -/

/-- Four words with the same fields. -/
def orders : List (List (Fin 7)) := [all, [1, 0, 2, 3, 4, 5, 6], [1, 0, 2, 3, 4, 5, 6], [6, 5, 4, 3, 2, 1, 0]]

/-- **All masks are equal**, and a question is still counted: three of four say that `1` comes before `0`. -/
theorem constant : Masks (left orders) all (List.replicate 4 all) ∧
    ∀ rs, Marks (left orders) all (List.replicate 4 all) (1, 0) rs → times rs all = 3 := by
  have M : Masks (left orders) all (List.replicate 4 all) := isMasks_iff.mp (by decide +kernel)
  refine ⟨M, fun rs R => ?_⟩
  have := R.count_apart (m := 2) (List.mem_finRange 2) (by decide) (d := all) fun e he _ => List.eq_of_mem_replicate he
  exact this.symm.trans (by decide +kernel)

/-- **Two masks that become equal**: without `0` the full mask and the one without `0` can't be told apart. The view
shows one yes to `(4, 3)`, which is the sum. Without `1` it shows that it is the full mask's. -/
theorem collision {rs : List (List (Fin 7) × Bool)} (R : Marks five all fiveMasks (4, 3) rs) :
    times rs all + times rs [1, 2, 3, 4, 5, 6] = 1 ∧ times rs [1, 2, 3, 4, 5, 6] = 0 := by
  constructor
  · refine .trans (R.count_two (m := 0) (List.mem_finRange 0) (by decide) (by decide) (by decide) ?_).symm
        (by decide +kernel)
    decide +kernel
  · exact .trans (R.count_apart (m := 1) (List.mem_finRange 1) (by decide) (by decide +kernel)).symm (by decide +kernel)

/-! ## Where it fails -/

/-- Four words for each of four fields. Without `3` each of the others is alone in one word. With `3` two of the other
three are there, each in a word with `3`. -/
def starViews : Fin 4 → List (List (Fin 4))
  | 0 => [[], [], [2, 3], [1, 3]]
  | 1 => [[], [], [2, 3], [0, 3]]
  | 2 => [[], [], [1, 3], [0, 3]]
  | 3 => [[], [0], [1], [2]]

theorem star_parts : Anchors.Parts 4 starViews (List.finRange 4) := by
  have h : ∀ i j : Fin 4, i ≠ j → sameBag ((starViews i).map (without j)) ((starViews j).map (without i)) = true :=
      by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, fun m hm w hw x hx => ⟨List.mem_finRange x,
    (by decide +kernel : ∀ m ∈ List.finRange 4, ∀ w ∈ starViews m, ∀ x ∈ w, x ≠ m) m hm w hw x hx⟩, fun i _ j _ e =>
      sameBag_iff.mp (h i j e)⟩

theorem add_apart {ρ : Type} {p a b c : ρ → Bool} : ∀ {l : List ρ}, (∀ r ∈ l, (a r && b r) = false ∧
    (a r && c r) = false ∧
    (b r && c r) = false) → (l.countP fun r => p r && a r) + (l.countP fun r => p r && b r) +
        (l.countP fun r => p r && c r) ≤
      l.countP p
  | [], _ => Nat.le_refl 0
  | List.cons r l, h => by
    have ih := add_apart (p := p) fun r hr => h r (.tail _ hr)
    have h := h r List.mem_cons_self
    simp only [List.countP_cons]
    revert h
    cases p r <;> cases a r <;> cases b r <;> cases c r <;> intro h <;>
      first
        | (simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]; omega)
        | exact Bool.noConfusion h.1 | exact Bool.noConfusion h.2.1 | exact Bool.noConfusion h.2.2

/-- **Four fields aren't enough**: these views agree, and no masks give them. Two words have `3`, but three would be
needed. -/
theorem star : Anchors.Parts 4 starViews (List.finRange 4) ∧ ¬ ∃ ms, Masks starViews (List.finRange 4) ms := by
  refine ⟨star_parts, fun ⟨ms, M⟩ => ?_⟩
  have see (m : Fin 4) (p : List (Fin 4) → Bool) (hp : ∀ d, p (without m d) = p d) :
      ms.countP p = ((starViews m).map (mask (List.finRange 4))).countP p := by
    have := (M.shows m (List.mem_finRange m)).countP_eq p
    rw [List.countP_map (l := ms)] at this
    exact (this.trans (List.countP_congr fun d _ => by show p (without m d) = true ↔ _; rw [hp])).symm
  have has {x m : Fin 4} (ne : x ≠ m) (d : List (Fin 4)) : decide (x ∈ without m d) = decide (x ∈ d) :=
    decide_eq_decide.mpr (has_without ne d)
  have three := (see 0 (fun d => decide (3 ∈ d)) (has (by decide))).trans (by decide +kernel : _ = 2)
  have s₂ := (see 0 (fun d => decide (3 ∈ d) && decide (2 ∈ d)) fun d => by rw [has (by decide), has (by decide)]).trans
    (by decide +kernel : _ = 1)
  have s₁ := (see 0 (fun d => decide (3 ∈ d) && decide (1 ∈ d)) fun d => by rw [has (by decide), has (by decide)]).trans
    (by decide +kernel : _ = 1)
  have s₀ := (see 1 (fun d => decide (3 ∈ d) && decide (0 ∈ d)) fun d => by rw [has (by decide), has (by decide)]).trans
    (by decide +kernel : _ = 1)
  have apart : ∀ d ∈ ms, (decide (0 ∈ d) && decide (1 ∈ d)) = false ∧ (decide (0 ∈ d) && decide (2 ∈ d)) = false ∧
      (decide (1 ∈ d) && decide (2 ∈ d)) = false := fun d hd => by
    have := (M.shows 3 (List.mem_finRange 3)).mem_iff.mpr (List.mem_map_of_mem hd)
    have a := (by decide +kernel : ∀ e ∈ (starViews 3).map (mask (List.finRange 4)),
      (decide (0 ∈ e) && decide (1 ∈ e)) = false ∧
      (decide (0 ∈ e) && decide (2 ∈ e)) = false ∧ (decide (1 ∈ e) && decide (2 ∈ e)) = false) _ this
    rwa [has (by decide), has (by decide), has (by decide)] at a
  have := add_apart (p := fun d => decide (3 ∈ d)) apart
  omega

/-- **Three fields can be needed** to tell four masks apart: no two fields do it for the empty mask and three with one
field. -/
theorem three_needed : ∀ a b : Fin 7, ∃ d ∈ [[], [0], [1], [(2 : Fin 7)]], ∃ e ∈ [[], [0], [1], [(2 : Fin 7)]],
    d ≠ e ∧ bits [a, b] d = bits [a, b] e := by decide +kernel

/-- **Other masks are refused**: the full mask instead of the one without `0`. -/
theorem wrong_masks : ¬ Masks five all [all, [0, 2, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6], all] := fun M =>
  absurd (isMasks_iff.mpr M) (by decide +kernel)

/-- **Other marks are refused**: the exchange in the slot without `1`. -/
theorem wrong_marks : ¬ Marks five all fiveMasks (4, 3) (fiveMasks.map fun d =>
    (d, decide (d = [0, 2, 3, 4, 5, 6]))) := fun M =>
  absurd (isMarks_iff.mpr M) (by decide +kernel)

end Cleap.Tests.REP180

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.carry
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.separate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.separate
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.corner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.corner
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.look_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.look_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.visible
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.triples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.triples
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.labelled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.labelled
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.Labelled.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.Labelled.unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.key
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.masks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.masks_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.masks_unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.marks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.marks_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.marks_unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.Marks.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.Marks.count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.Marks.count_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.Marks.count_apart
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.Marks.count_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.Marks.count_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.Masks.anchors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.Masks.anchors
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Masks.Masks.mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Masks.Masks.mem_iff
/-- info: 'Cleap.Tests.REP180.of_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.of_table
/-- info: 'Cleap.Tests.REP180.isMasks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.isMasks_iff
/-- info: 'Cleap.Tests.REP180.isMarks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.isMarks_iff
/-- info: 'Cleap.Tests.REP180.five_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.five_masks
/-- info: 'Cleap.Tests.REP180.lone_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.lone_masks
/-- info: 'Cleap.Tests.REP180.five_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.five_marks
/-- info: 'Cleap.Tests.REP180.five_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.five_joint
/-- info: 'Cleap.Tests.REP180.five_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.five_only
/-- info: 'Cleap.Tests.REP180.constant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.constant
/-- info: 'Cleap.Tests.REP180.collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.collision
/-- info: 'Cleap.Tests.REP180.star_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.star_parts
/-- info: 'Cleap.Tests.REP180.add_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.add_apart
/-- info: 'Cleap.Tests.REP180.star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.star
/-- info: 'Cleap.Tests.REP180.three_needed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.three_needed
/-- info: 'Cleap.Tests.REP180.wrong_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.wrong_masks
/-- info: 'Cleap.Tests.REP180.wrong_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP180.wrong_marks
