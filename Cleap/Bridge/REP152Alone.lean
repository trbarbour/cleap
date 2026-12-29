import Cleap.Bridge.REP150Learn

/-!
# Cleap.Bridge.REP152Alone: when a set of words is a whole table (step REP152)

doc/TASK-LEAN-AFTER-1314.md. A search in the style of step REP150 ends with "the table has all words of one of these sets". Here the
kernel finds that such a set leaves no room for another word: then the table is this set.

* `whole`: the check for a set of words, given by a bit for the number of each. **`whole_sound`**: a table that has all these words
  has no others.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Learn

open Absent (Word)
open Reuse (Setup Tree lor_bit land_bit land_zero code_inj code_lt)

/-- The numbers of the words in a set, without the empty word. -/
def listOf (Z : Setup) (n : Nat) : List Nat := (List.range Z.size).filter fun i => !Nat.beq i 0 && n.testBit i

/-- Whether the known words are those of `n`, and each other word serves a demand that has all its words. -/
noncomputable def filled (Z : Setup) (k n s f : Nat) : Bool :=
  Nat.beq (Nat.shiftRight s Z.size) n && (List.range Z.size).all fun i => n.testBit i ||
    match get (entries Z k) i with
    | none => false
    | some e => !Nat.beq (Nat.land e.mask f) 0

/-- **Whether these words are a whole table.** -/
noncomputable def whole (Z : Setup) (k : Nat) (gone : List Word) (n : Nat) : Bool :=
  load Z.size (single Z gone) (entries Z k) (filled Z k n) (0 :: listOf Z n) 0 (shut Z gone)

section
variable {Z : Setup} (G : Z.Good) {ws gone : List Word} (S : Lacks ws gone Z.xs) (hl : Z.xs.length ≤ Z.long)
include G S hl

theorem filled_sound {k n s f : Nat} (h : filled Z k n s f = true) (F : Fits Z ws s f) {w : Word} (hw : w ∈ ws) :
    n.testBit (Z.code w) = true := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have h₁ : s >>> Z.size = n := Nat.eq_of_beq_eq_true h₁
  have mw := Pairs.in_words G S hl hw
  obtain ⟨H, F⟩ := F
  have done (hH : H w) : n.testBit (Z.code w) = true := by
    rw [← h₁, Nat.testBit_shiftRight]; exact (F.known w mw).mpr hH
  have t := List.all_eq_true.mp h₂ (Z.code w) (List.mem_range.mpr (code_lt G mw))
  rcases Bool.or_eq_true_iff.mp t with t | t
  · exact t
  have e : get (entries Z k) (Z.code w) = some (entry Z k w) := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp mw
    have c := code_at G (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
    cases g : get (entries Z k) (Z.code w) with
    | none => rw [g] at t; cases t
    | some x =>
      rw [get_eq] at g
      have h := Tree.get_at g
      rw [List.getElem?_map, c, List.getElem?_eq_getElem hi, e] at h
      exact h.symm
  rw [e] at t
  replace t : (!Nat.beq (Nat.land (entry Z k w).mask f) 0) = true := t
  have t : Nat.beq (Nat.land (entry Z k w).mask f) 0 = false := by
    cases c : Nat.beq (Nat.land (entry Z k w).mask f) 0 with
    | false => rfl
    | true => rw [c] at t; cases t
  refine Decidable.byContradiction fun no => Bool.false_ne_true (t.symm.trans (land_zero.mpr fun b hb hf => ?_))
  rcases mask_bit.mp hb with rfl | ⟨m, hm, rfl⟩
  · exact no (done (F.shut w mw hf hw))
  · exact no (done ((F.full m _ (ask_of G hl (S.nodup w hw) (S.over w hw) hm)).mp hf w hw rfl))

/-- **A table with all words of a whole set has no others.** -/
theorem whole_sound (ha : apart Z.xs gone = true) {k n : Nat} (h : whole Z k gone n = true)
    (hs : ∀ v ∈ Z.words, n.testBit (Z.code v) = true → v ∈ ws) {w : Word} (hw : w ∈ Z.words) :
    w ∈ ws ↔ n.testBit (Z.code w) = true := by
  refine ⟨fun mw => Decidable.byContradiction fun no => ?_, hs w hw⟩
  refine load_sound G S hl ha (go := filled Z k n) (fun s f t F => no (filled_sound G S hl t F mw)) (fun v hv hc => ?_) h
    (start S hl ha G)
  rcases List.mem_cons.mp hc with hc | hc
  · have e : Z.code [] = 0 := by
      show Reuse.rank Z.ks [] [] = 0
      unfold Reuse.rank; cases Z.ks <;> rfl
    exact code_inj G hv (Pairs.in_words G S hl S.empty) (hc.trans e.symm) ▸ S.empty
  · exact hs v hv (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).2

end

end Cleap.Trace.Obs.FieldsEnv.Open.Learn
