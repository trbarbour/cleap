import Cleap.Bridge.REP186Fast
import Cleap.Bridge.REP185ARoute
import Cleap.Tests.REP151BSix

/-!
# Cleap.Tests.REP186Words: the words over seven fields, each from its number (step REP186)

doc/trace/REP186.md. **`words_at`**: the word that `wordOf` makes from a number is the word with this number, for all 13,700. So the search
needs no tree of words, see `Cleap/Bridge/REP186Fast.lean`.
-/

namespace Cleap.Tests.REP186

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Open.Several.Bare (plain plain_iff every of_every)
open Absent (Word)
open REP150 (S₆)
open REP151B (S₇ good₇)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The word with a number: its first letter is the `(n - 1) / k`-th of `xs`, and so on. -/
noncomputable def unrank (ks : List Nat) : Word → Nat → Word :=
  List.rec (fun _ _ => []) (fun k _ next xs n => Bool.rec
    ((fun q => xs.getD q 0 :: next (xs.eraseIdx q) (Nat.mod (Nat.pred n) k)) (Nat.div (Nat.pred n) k)) [] (Nat.beq n 0)) ks

/-- The words over seven fields. -/
noncomputable def wordOf (n : Nat) : Word := unrank [1957, 326, 65, 16, 5, 2, 1] (List.range 7) n

/-- The words over six fields. -/
noncomputable def sixOf (n : Nat) : Word := unrank [326, 65, 16, 5, 2, 1] (List.range 6) n

theorem fine_six : every (fun n => (fun w => Nat.beq (code S₆ w) n && (List.all w (Nat.blt · 6) && plain w)) (sixOf n)) (List.range 1957) = true := by
  decide +kernel

/-- Is this the word with the number `n`? -/
noncomputable def fine (n : Nat) : Bool :=
  (fun w => Nat.beq (code S₇ w) n && (List.all w (Nat.blt · 7) && plain w)) (wordOf n)

theorem fine_low : every fine (List.range 6850) = true := by decide +kernel
theorem fine_high : every (fun n => fine (Nat.add 6850 n)) (List.range 6850) = true := by decide +kernel

/-- **These are all words**, each at its place. -/
theorem words_at (n : Nat) (hn : n < S₇.size) : S₇.words[n]? = some (wordOf n) := by
  have hn' : n < 13700 := hn
  have f : fine n = true := by
    by_cases h : n < 6850
    · exact of_every fine_low n (List.mem_range.mpr h)
    · have := of_every fine_high (n - 6850) (List.mem_range.mpr (by omega))
      rwa [show Nat.add 6850 (n - 6850) = n from Nat.add_sub_cancel' (Nat.le_of_not_lt h)] at this
  obtain ⟨c, f⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨o, p⟩ := Bool.and_eq_true_iff.mp f
  have m : wordOf n ∈ S₇.words := word_of good₇ (by decide) (plain_iff p) fun x hx =>
    List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))
  have c : S₇.code (wordOf n) = n := code_eq.symm.trans (Nat.eq_of_beq_eq_true c)
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp m
  have e : S₇.words[i]? = some (wordOf n) := List.getElem?_eq_some_iff.mpr ⟨hi, e⟩
  exact (Learn.code_at good₇ e).symm.trans c ▸ e

/-- The search of `refuted`, with these words. -/
theorem same_search {os ws cs : List Nat} : Several.refuted₃ S₇ wordOf (Several.steps S₇.ks) os ws cs = Several.refuted S₇ 14 os ws cs :=
  Several.refuted₃_eq good₇ words_at (fun w hw m hm => ask_of good₇ (by decide) (good₇.only w hw).1 (good₇.only w hw).2.1 hm) (by decide)

end Cleap.Tests.REP186
