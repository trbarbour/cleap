import Cleap.Bridge.REP185ARoute
import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASound: what the checks of `REP185ACheck` mean (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md.

* **`none_of`**: if the searches end and all states are fair, no table has a pattern whose ways end in searches.
-/

namespace Cleap.Tests.REP185A

open Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Several Bare
open Absent (Word)
open REP150 (S₆ good₆)
open REP151B (S₇ good₇)

/-! ## The words of a state -/

theorem marks_append {Z : Setup} {B : List Word} : ∀ {A : List Word}, marks Z (A ++ B) = Nat.lor (marks Z A) (marks Z B)
  | [] => (Nat.zero_or _).symm
  | w :: A => by
    show Nat.lor (bit (code Z w)) (marks Z (A ++ B)) = Nat.lor (Nat.lor (bit (code Z w)) (marks Z A)) (marks Z B)
    rw [marks_append]; exact (Nat.or_assoc _ _ _).symm

/-- For any words, so that the kernel doesn't work out those of `coreWords` here. -/
theorem marks_either {Z : Setup} {A B : List Word} {n : Nat} (h : n = marks Z A) : ∀ {b : Bool},
    (bif b then Nat.lor n (marks Z B) else marks Z B) = marks Z (bif b then A ++ B else B)
  | false => rfl
  | true => by rw [h]; exact marks_append.symm

theorem core_marks : coreMarks = marks S₇ coreWords := rfl

theorem marks_of {s : State} : marksOf s = marks S₇ (wordsOf s) := marks_either core_marks

theorem sound_core : Bare.sound coreWords = true := by decide +kernel

theorem sound_words {s : State} (h : Bare.sound (s.2.1.map word) = true) : Bare.sound (wordsOf s) = true := by
  unfold wordsOf
  cases s.1 with
  | false => exact h
  | true => exact List.all_append.trans (by rw [show coreWords.all _ = true from sound_core]; exact h)

/-- The same names change nothing. -/
theorem old_same {w : Word} (small : ∀ x ∈ w, x < 7) : old seven false w = w := by
  show w.map (seven.getD · 0) = w
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  have hx : x < seven.length := small x hx
  rw [← List.getElem_eq_getD (h := hx)]
  exact List.getElem_range _

/-! ## A state -/

section
variable {i : Nat}

theorem named_iff (h : named i = true) : Bare.sound (node i).words = true ∧
    (∀ σ ∈ (node i).names, σ.1.Perm seven ∧ (node i).words.all (fun w => Nat.testBit (marks S₇ (node i).words) (code S₇ (old σ.1 σ.2 w))) = true) ∧
    ∀ j ∈ (node i).lessons, (lesson j).gap < 7 ∧ (lesson j).known S₇ S₆ 11 (marks S₇ (node i).words) = true := by
  unfold named at h
  dsimp only at h
  rw [marks_of] at h
  obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨sound_words h₁, fun σ hσ => ?_, fun j hj => ?_⟩
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₂ σ hσ)
    exact ⟨of_perm a, b⟩
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₃ j hj)
    exact ⟨Nat.blt_eq.mp a, b⟩

/-- A kid of a step has only words that the state and the table have. -/
theorem child_sound {Z : Setup} {s : State} {Y : List Nat} {sol : Nat} {k : Nat × List Nat × Bool} (h : child Z (marksOf s) s Y sol k = true) :
    k.2.1.Perm seven ∧ ∀ w ∈ (node k.1).words, old k.2.1 k.2.2 w ∈ wordsOf s ∨ gives S₇ Z (marks S₇ (wordsOf s)) Y sol k.2.1 k.2.2 [w] = true := by
  obtain ⟨a, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_perm a, fun w hw => ?_⟩
  have one {B : List Word} (hB : gives S₇ Z (marksOf s) Y sol k.2.1 k.2.2 B = true) (hw : w ∈ B) :
      gives S₇ Z (marks S₇ (wordsOf s)) Y sol k.2.1 k.2.2 [w] = true := by
    rw [← marks_of]
    exact List.all_eq_true.mpr fun v hv => List.mem_singleton.mp hv ▸ List.all_eq_true.mp hB w hw
  dsimp only at h
  cases e : (s.1 && ((state k.1).1 && (!k.2.2 && k.2.1 == seven))) with
  | false => rw [e] at h; exact .inr (one h hw)
  | true =>
    rw [e] at h
    obtain ⟨e₁, e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨e₂, e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨e₃, e₄⟩ := Bool.and_eq_true_iff.mp e
    have hw : w ∈ wordsOf (state k.1) := hw
    unfold wordsOf at hw
    rw [e₂] at hw
    rcases List.mem_append.mp hw with hw | hw
    · refine .inl ?_
      rw [eq_of_beq e₄, (Bool.not_eq_true' _).mp e₃, old_same (sound_word sound_core hw).2]
      unfold wordsOf
      rw [e₁]
      exact List.mem_append.mpr (.inl hw)
    · exact .inr (one h hw)

theorem steps_sound (sn : ∀ i, Bare.sound (node i).words = true) {w : Way} (h : steps (marksOf (state i)) (state i) w = true) {p : Pattern}
    (f : free p w.letters = true) (I : Is (node i).words p) : ∃ k ∈ w.kids, k.2.1.Perm seven ∧ Is (node k.1).words (after p k.2.1) := by
  obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₂, h⟩ := Bool.and_eq_true_iff.mp h
  have sub : ∀ y ∈ w.letters, y ∈ seven := fun y hy => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp h₂ y hy))
  -- with the setup for the number of these letters
  have H {Z : Setup} {d : Nat} (G : Z.Good) (e : Nat.beq w.letters.length Z.xs.length = true) (eZ : Z.xs = List.range Z.xs.length)
      (lZ : Z.xs.length ≤ Z.long) (h : stepsIn Z d (marksOf (state i)) (state i) w = true) : ∃ k ∈ w.kids, k.2.1.Perm seven ∧ Is (node k.1).words (after p k.2.1) := by
    have e := Nat.eq_of_beq_eq_true e
    unfold stepsIn at h
    cases c : tables Z d (inside w.letters (wordsOf (state i))) [] (read 11 w.cert) with
    | none => rw [c] at h; cases h
    | some sols =>
      rw [c] at h
      obtain ⟨_, hk₀, hρ, J⟩ := I.facet good₇ rfl (Nat.le_refl 7) G (plain_iff h₁) sub (e ▸ eZ) (e ▸ lZ) f c
        (kids := w.kids.map fun k => ((node k.1).words, k.2.1, k.2.2)) fun sol hs => by
          obtain ⟨k, hk, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h sol hs)
          exact ⟨_, List.mem_map_of_mem hk, (child_sound h).1, sn k.1, (child_sound h).2⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₀
      exact ⟨k, hk, hρ, J⟩
  cases e : Nat.beq w.letters.length 3 with
  | true => rw [e] at h; exact H good₃ e rfl (Nat.le_refl 3) h
  | false =>
    rw [e] at h
    cases e' : Nat.beq w.letters.length 4 with
    | true => rw [e'] at h; exact H good₄ e' rfl (Nat.le_refl 4) h
    | false =>
      rw [e'] at h
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
      exact H good₆ a rfl (Nat.le_refl 6) b

end

/-! ## All states -/

/-- What the modules with the parts prove. -/
structure Checked : Prop where
  named : ∀ i < 190, named i = true
  moved : ∀ i < 190, ∀ w ∈ (state i).2.2.2.2, steps (marksOf (state i)) (state i) w = true
  ends : ∀ l ∈ lessons, l.gap < 7 ∧ (opened l).right S₆ 11 = true

theorem beyond {i : Nat} (h : ¬ i < 190) : state i = (false, [], [], [], []) := by
  unfold state
  cases e : Nat.blt i 190 with
  | true => exact (h (Nat.blt_eq.mp e)).elim
  | false => rfl

theorem named_beyond : Bare.sound [] = true := rfl

theorem sound_all (C : Checked) (i : Nat) : Bare.sound (node i).words = true := by
  by_cases h : i < 190
  · exact (named_iff (C.named i h)).1
  · unfold node; rw [beyond h]; exact named_beyond

theorem lesson_mem {j : Nat} (h : (lesson j).gap < 7) : lesson j ∈ lessons := by
  unfold lesson at h ⊢
  cases e : get lessonTree j with
  | none => rw [e] at h; exact absurd h (by decide)
  | some l => rw [get_eq] at e; exact Tree.of_get e

/-- **No table has a pattern whose ways end in searches.** -/
theorem none_of (C : Checked) {n i c : Nat} (h : route node lesson n i c = true) : ¬ Is (node i).words (decode c) := by
  refine route_sound (fun i σ hσ => ?_) (fun i j hj p f => ?_) (fun i w hw p f I => ?_) n i c h
  · by_cases hi : i < 190
    · obtain ⟨s, a, _⟩ := named_iff (C.named i hi)
      exact ⟨(a σ hσ).1, fun p I => I.keeps good₇ rfl (Nat.le_refl 7) (a σ hσ).1 s (a σ hσ).2⟩
    · unfold node at hσ; rw [beyond hi] at hσ; exact nomatch hσ
  · by_cases hi : i < 190
    · obtain ⟨_, _, b⟩ := named_iff (C.named i hi)
      obtain ⟨g, k⟩ := b j hj
      -- `opened` has the same letter, lists and words
      exact closed good₇ rfl (Nat.le_refl 7) good₆ rfl (Nat.le_refl 6) (l := opened (lesson j)) (List.mem_range.mpr g)
        (C.ends _ (lesson_mem g)).2 k f
    · unfold node at hj; rw [beyond hi] at hj; exact nomatch hj
  · by_cases hi : i < 190
    · exact steps_sound (sound_all C) (C.moved i hi w hw) f I
    · unfold node at hw; rw [beyond hi] at hw; exact nomatch hw

end Cleap.Tests.REP185A
