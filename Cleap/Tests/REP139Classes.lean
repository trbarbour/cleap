import Cleap.Bridge.REP139Present
import Cleap.Tests.REP81Two
import Cleap.Tests.REP94Four

/-!
# Cleap.Tests.REP139Classes: the spare words of tails for seven fields have at most three classes (step REP139)

doc/TASK-LEAN-AFTER-1258.md; results in doc/reports/REPORT-REP139.md. This module uses `Cleap.Bridge.REP139Present` as another
study would. The premise `Sorted` is what step REP137 is to prove.

* **`no_four`**: tails for seven fields that meet the condition of step REP46 don't have four questions from different classes
  in their spare lists, or more. **`no_four_over`**: the same for any words that the tails have too many.
  `three_classes`: so a list of questions from different classes has three at most.
* The review's example, four words that differ from `0123456` by one swap each: `swaps_agree`, `swaps_four`, `swaps_sorted`:
  the triples fit together, have four classes, and meet the premise. **`swaps_no_tails`**: so they are no table's spare lists.
* `face_tight`, `face_open`: a field that all spare lists have, and one that they don't.
* Controls. `empty_needed`: without the empty tail no face is tight. `three_fine`: three classes don't use all fields.
-/

namespace Cleap.Tests.REP139

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Present
open Extra (spare)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {P : α → List (List α)}

/-- **Four classes are impossible for tails.** All fields but one are in every word that is too many. So six faces are tight,
and step REP94 allows four. -/
theorem no_four_over (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Over ws xs P) (S : Sorted P xs) :
    ¬ ∃ q₁ q₂ q₃ q₄, Four P xs q₁ q₂ q₃ q₄ := fun ⟨_, _, _, _, F⟩ => by
  let v (x : α) : Bool := decide (Varies P xs (x, x))
  -- The fields whose presence varies are one at most.
  have one : (xs.filter v).length ≤ 1 := by
    cases c : xs.filter v with
    | nil => exact Nat.zero_le _
    | cons x l =>
      have hd : (x :: l).Nodup := c ▸ hn.sublist List.filter_sublist
      refine length_le_of_nodup (xs := [x]) hd fun y hy => List.mem_singleton.mpr ?_
      have var {z : α} (hz : z ∈ x :: l) := of_decide_eq_true (List.mem_filter.mp (c ▸ hz : z ∈ xs.filter v)).2
      exact S.one_varies hn (Nat.le_of_eq h₇.symm) F (var hy) (var List.mem_cons_self)
  have six := split_length v xs
  have := REP94.four hn h₇ all (hn.sublist List.filter_sublist) (ms := xs.filter fun x => !v x) (ws := ws) fun x hx =>
    O.tight hn (by omega) (all x) (S.present (O.fit hn) F (all x) (of_decide_eq_false (by
      have := (List.mem_filter.mp hx).2
      exact Bool.not_eq_true' .. |>.mp this)))
  omega

/-- **At most three classes**, for all tails that meet the condition. They may have any number of spare lists. -/
theorem no_four (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs)
    (S : Sorted (spare ws xs) xs) : ¬ ∃ q₁ q₂ q₃ q₄, Four (spare ws xs) xs q₁ q₂ q₃ q₄ :=
  no_four_over hn h₇ all (over_spare hn h) S

/-- The same for a list of questions: if they vary and are from different classes, they are three at most. -/
theorem three_classes (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs)
    (S : Sorted (spare ws xs) xs) : ∀ qs : List (α × α), (∀ q ∈ qs, Varies (spare ws xs) xs q) →
    (qs.Pairwise fun q r => ¬ Linked (spare ws xs) xs q r) → qs.length ≤ 3
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ => by simp only [List.length_cons, List.length_nil]; omega
  | q₁ :: q₂ :: q₃ :: q₄ :: rs, hv, hd => (no_four hn h₇ all h S ⟨q₁, q₂, q₃, q₄, fun q hq => hv q (List.mem_append_left rs hq),
      hd.sublist (List.sublist_append_left [q₁, q₂, q₃, q₄] rs)⟩).elim

end

/-! ## Four words with one swap each -/

/-- The word in order, and four words with two neighbours swapped. -/
def line : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
def swapped : List (List (Fin 7)) :=
  [[1, 0, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 6, 5]]

/-- Without `m`, the four words less one that is in order. -/
def swaps (m : Fin 7) : List (List (Fin 7)) := (swapped.map (without m)).erase (without m line)

/-- Whether the same words are in two lists, each as often. -/
def alike {n : Nat} (p q : List (List (Fin n))) : Bool := (p ++ q).all fun v => p.count v == q.count v

theorem alike_perm {n : Nat} {p q : List (List (Fin n))} (h : alike p q = true) : p.Perm q := Extra.perm_of_count fun v => by
  by_cases c : v ∈ p ++ q
  · exact eq_of_beq (List.all_eq_true.mp h v c)
  · rw [List.count_eq_zero.mpr fun h => c (List.mem_append_left _ h),
      List.count_eq_zero.mpr fun h => c (List.mem_append_right _ h)]

/-- **There are three words for each field, and they fit together.** Each word has all other fields. -/
theorem swaps_agree : (∀ m, (swaps m).length = 3) ∧ Fit swaps (digits 7) ∧ ∀ m, ∀ w ∈ swaps m, ∀ x, x ≠ m → x ∈ w := by
  have h : ((digits 7).all fun i => (digits 7).all fun j => alike ((swaps i).map (without j)) ((swaps j).map (without i))) =
      true := by decide +kernel
  exact ⟨by decide +kernel, fun i hi j hj _ => alike_perm (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj),
    by decide +kernel⟩

/-- The questions whose answers differ: the four pairs, in both orders. The class is the pair. -/
def pairs : List (Fin 7 × Fin 7) := [(0, 1), (1, 0), (1, 2), (2, 1), (3, 4), (4, 3), (5, 6), (6, 5)]
def pairOf (q : Fin 7 × Fin 7) : Nat := (q.1.val + q.2.val) / 3

theorem varies_iff : ∀ a b, Varies swaps (digits 7) (a, b) ↔ (a, b) ∈ pairs := by
  have h : ∀ a ∈ digits 7, ∀ b ∈ digits 7, Varies swaps (digits 7) (a, b) ↔ (a, b) ∈ pairs := by decide +kernel
  exact fun a b => h a (List.mem_finRange a) b (List.mem_finRange b)
theorem linked_iff : ∀ q ∈ pairs, ∀ r ∈ pairs, Linked swaps (digits 7) q r ↔ pairOf q = pairOf r := by decide +kernel

/-- **Four classes.** -/
theorem swaps_four : Four swaps (digits 7) (0, 1) (1, 2) (3, 4) (5, 6) := by
  have h : (∀ q ∈ [(0, 1), (1, 2), (3, 4), (5, 6)], q ∈ pairs) ∧
    [(0, 1), (1, 2), (3, 4), (5, 6)].Pairwise fun q r : Fin 7 × Fin 7 => pairOf q ≠ pairOf r := by decide
  exact ⟨fun q hq => (varies_iff ..).mpr (h.1 q hq), h.2.imp_of_mem fun hq hr ne l =>
    ne ((linked_iff _ (h.1 _ hq) _ (h.1 _ hr)).mp l)⟩

/-- **The premise holds here too**, so the example is within the reach of the theorem. -/
theorem swaps_sorted : Sorted swaps (digits 7) where
  trans hp hq hr h h' := by
    have hp := (varies_iff ..).mp hp
    have hq := (varies_iff ..).mp hq
    have hr := (varies_iff ..).mp hr
    exact (linked_iff _ hp _ hr).mpr (((linked_iff _ hp _ hq).mp h).trans ((linked_iff _ hq _ hr).mp h'))
  cover q₁ q₂ q₃ q₄ F x _ := by
    have h : ∀ q₁ ∈ pairs, ∀ q₂ ∈ pairs, pairOf q₁ ≠ pairOf q₂ → ∀ q₃ ∈ pairs, pairOf q₁ ≠ pairOf q₃ → pairOf q₂ ≠ pairOf q₃ →
        ∀ q₄ ∈ pairs, pairOf q₁ ≠ pairOf q₄ → pairOf q₂ ≠ pairOf q₄ → pairOf q₃ ≠ pairOf q₄ →
        ∀ x, ∃ q ∈ [q₁, q₂, q₃, q₄], x = q.1 ∨ x = q.2 := by decide +kernel
    have m := List.forall_mem_cons.mp F.varies
    have m₂ := List.forall_mem_cons.mp m.2
    have m₃ := List.forall_mem_cons.mp m₂.2
    have v₁ := (varies_iff ..).mp m.1
    have v₂ := (varies_iff ..).mp m₂.1
    have v₃ := (varies_iff ..).mp m₃.1
    have v₄ := (varies_iff ..).mp (m₃.2 q₄ List.mem_cons_self)
    have a := List.pairwise_cons.mp F.apart
    have a₂ := List.pairwise_cons.mp a.2
    have a₃ := List.pairwise_cons.mp a₂.2
    have b₁ := List.forall_mem_cons.mp a.1
    have b₁' := List.forall_mem_cons.mp b₁.2
    have b₂ := List.forall_mem_cons.mp a₂.1
    have ne {q r : Fin 7 × Fin 7} (hq : q ∈ pairs) (hr : r ∈ pairs) (n : ¬ Linked swaps (digits 7) q r) : pairOf q ≠ pairOf r :=
      fun e => n ((linked_iff q hq r hr).mpr e)
    exact h q₁ v₁ q₂ v₂ (ne v₁ v₂ b₁.1) q₃ v₃ (ne v₁ v₃ b₁'.1) (ne v₂ v₃ b₂.1) q₄ v₄ (ne v₁ v₄ (b₁'.2 q₄ List.mem_cons_self))
      (ne v₂ v₄ (b₂.2 q₄ List.mem_cons_self)) (ne v₃ v₄ (a₃.1 q₄ List.mem_cons_self)) x

/-- **No tails have these words too many**, although the words fit together. -/
theorem swaps_no_tails : ¬ ∃ ws, Over ws (digits 7) swaps := fun ⟨_, O⟩ =>
  no_four_over (List.nodup_finRange 7) (by decide) List.mem_finRange O swaps_sorted ⟨_, _, _, _, swaps_four⟩

/-! ## One face -/

open REP61Six (a b c d four four_tight four_digits)

/-- The table for four fields of step REP61, with the tail `d, a, b` twice more. -/
def more : List (List (Fin 4)) := [d, a, b] :: [d, a, b] :: four

theorem more_over : Over more (digits 4) (spare more (digits 4)) := over_spare four_digits.1
  (((tight_iff four_digits.1 four_digits.2).mp four_tight).1.mono fun _ h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-- **A field that all spare lists have**: the tails without `d` are a tight table for `a`, `b`, `c`. -/
theorem face_tight : Tight (keep (without d (digits 4)) more) (without d (digits 4)) :=
  more_over.tight four_digits.1 (by decide) (List.mem_finRange d) (by decide +kernel)

/-- **A field that they don't have**: the tails without `c` aren't, since `d, a, b` is there more than once. -/
theorem face_open : ¬ Tight (keep (without c (digits 4)) more) (without c (digits 4)) := fun T =>
  absurd T.distinct (by decide +kernel)

/-! ## Controls -/

/-- **The empty tail is needed**: `a` and `b` alone give each required list once for two fields, and nothing is too many. But
the tails without `a` lack the empty one. -/
theorem empty_needed : (∀ m ∈ digits 2, ([[0], [1]].map (without m)).Perm (Extra.targets (digits 2) m)) ∧
    ¬ Tight (keep (without 0 (digits 2)) [[0], [1]]) (without 0 (digits 2)) :=
  ⟨fun m hm => alike_perm ((by decide +kernel : ∀ m ∈ digits 2, alike ([[0], [1]].map (without m)) (Extra.targets (digits 2) m) = true)
    m hm), fun T => absurd T.empty (by decide)⟩

/-- **Three classes don't use all fields**: here `5` and `6` are left. -/
theorem three_fine : ¬ ∀ x : Fin 7, ∃ q ∈ [((0 : Fin 7), (1 : Fin 7)), (1, 2), (3, 4)], x = q.1 ∨ x = q.2 := by decide

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP139.no_four_over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_four_over
/-- info: 'Cleap.Tests.REP139.no_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_four
/-- info: 'Cleap.Tests.REP139.three_classes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_classes
/-- info: 'Cleap.Tests.REP139.alike_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alike_perm
/-- info: 'Cleap.Tests.REP139.swaps_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swaps_agree
/-- info: 'Cleap.Tests.REP139.varies_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms varies_iff
/-- info: 'Cleap.Tests.REP139.linked_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms linked_iff
/-- info: 'Cleap.Tests.REP139.swaps_four' depends on axioms: [propext] -/
#guard_msgs in #print axioms swaps_four
/-- info: 'Cleap.Tests.REP139.swaps_sorted' depends on axioms: [propext] -/
#guard_msgs in #print axioms swaps_sorted
/-- info: 'Cleap.Tests.REP139.swaps_no_tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swaps_no_tails
/-- info: 'Cleap.Tests.REP139.more_over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms more_over
/-- info: 'Cleap.Tests.REP139.face_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms face_tight
/-- info: 'Cleap.Tests.REP139.face_open' depends on axioms: [propext] -/
#guard_msgs in #print axioms face_open
/-- info: 'Cleap.Tests.REP139.empty_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms empty_needed
/-- info: 'Cleap.Tests.REP139.three_fine' depends on axioms: [propext] -/
#guard_msgs in #print axioms three_fine

end Cleap.Tests.REP139
