import Cleap.Tests.REP16Needed

/-!
# Cleap.Tests.REP16Cases: the count of tests, and nested products computed (steps REP16.1 and REP16.2)

doc/TASK-LEAN-PARALLEL-501.md, REP16. The value is a bit beside a pair of bits. Its positions are the outer constructor
`O`, the first bit `B`, the inner constructor `C` and its bits `X` and `Y`.

* `number`: 325 sequences without repetitions, 65 after `pair_tests_iff`, and 23 after `tight_iff`.
* `gap_fails`: the deletion that isn't safe. `C` can't be left out of `C, B, X`.
* Pairs of programs with independent siblings, a shared coin, two coins at one place, and a field that nothing uses. For
  each, the tests that tell the two apart, and that the other tight tests don't.
* `own_choice`: a client that makes a choice of its own between `C` and `X`.
-/

namespace Cleap.Tests.REP16Cases

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Seen Cleap.Tests.TraceCount Cleap.Tests.REP9Independent
  Cleap.Tests.REP16Needed

/-! ## The count -/

/-- **From 325 to 65 to 23.** The second number is the outer constructor alone and the sequences without it. -/
theorem number : (seqs (Pos.all Three) 5).tail.length = 325 ∧
    1 + ((seqs (Pos.all Three) 4).tail.filter fun g => !decide (.con ∈ g)).length = 65 ∧
    (tightSeqs Three).length = 23 := by decide +kernel

/-- **The 23**: the outer constructor alone; the fifteen sequences of the three bits; and seven with `C`, where `C` is
alone, or has `B` directly after it, or is directly after `B` at the end. -/
theorem sequences : tightSeqs Three = [[O],
    [B], [B, C], [B, X], [B, X, Y], [B, Y], [B, Y, X],
    [C], [C, B], [C, B, X], [C, B, X, Y], [C, B, Y], [C, B, Y, X],
    [X], [X, B], [X, B, Y], [X, Y], [X, Y, B],
    [Y], [Y, B], [Y, B, X], [Y, X], [Y, X, B]] := by decide +kernel

/-- For a pair of bits the tight sequences are the five tests of `five_iff`, and for a bit there is one. -/
theorem smaller : tightSeqs .bit = [[.bit]] ∧
    tightSeqs Bits = [[.con], [.fst .bit], [.fst .bit, .snd .bit], [.snd .bit], [.snd .bit, .fst .bit]] := by decide +kernel

/-! ## The deletions, on every program -/

/-- `C` before `X`, and before `Y` after `B`. -/
example (e : STm [] Three) (ks : List Bool) : asked e C [X] ks = mapOut (put 0) (asked e X [] ks) :=
  asked_late e (p := C) (q := X) rfl (g := []) (g' := []) rfl rfl ks
example (e : STm [] Three) (ks : List Bool) : asked e B [C, Y] ks = mapOut (put 1) (asked e B [Y] ks) :=
  asked_late e (p := C) (q := Y) rfl (g := [B]) (g' := []) rfl rfl ks
/-- `C` after `X`, with `B` between the two. -/
example (e : STm [] Three) (ks : List Bool) : asked e X [B, C, Y] ks = mapOut (put 2) (asked e X [B, Y] ks) :=
  asked_early e (p := C) (q := X) rfl (g := [X, B]) (g' := [Y]) (by decide) rfl rfl ks

/-! ## Tables -/

/-- Exactly the tests `gs` tell the programs apart, among the 23. -/
def table (d : Nat) (e e' : Tm [] Three) (gs : List (List (Pos Three))) : Bool := (tightSeqs Three).all fun g =>
  if g ∈ gs then !g.isEmpty && fails d (up e) (up e') g else passes d (up e) (up e') g

theorem table_iff {d : Nat} {e e' : Tm [] Three} {gs : List (List (Pos Three))} (h : table d e e' gs = true) :
    ∀ g ∈ tightSeqs Three, AgreeOn (up e) (up e') g ↔ g ∉ gs := by
  intro g hg
  have h := List.all_eq_true.mp h g hg
  by_cases hm : g ∈ gs
  · rw [ite_eq_left hm] at h
    obtain ⟨hn, hf⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun hA => ?_, fun h => (h hm).elim⟩
    cases g with
    | nil => cases hn
    | cons l ls => exact (not_agree_of_fails hf hA).elim
  · rw [ite_eq_right hm] at h
    exact ⟨fun _ => hm, fun _ => agree_of_passes h⟩

/-! ## A field that nothing uses, and the deletion that fails

The second inner bit is `false` in both programs. The coin at the place 2 is tossed by the first inner bit alone in
`unused`, and by the inner constructor in `unusedPair`. -/

/-- `(coin 1, (coin 2, false))`. -/
def unused : Tm [] Three := .pair (coin 1) (.pair (coin 2) (.lit false))
/-- `(coin 1, (false, false) <|> (true, false))`, with the choice at the place 2. -/
def unusedPair : Tm [] Three :=
  .pair (coin 1) (.choice 2 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit false)))

/-- **`C` can't be deleted if `B` stands between it and `X`.** The two programs agree under `B, X` and differ under
`C, B, X`: one waits at the place 1 and the other at the place 2. The client that stops at `C` shows it. -/
theorem gap_fails : AgreeOn (up unused) (up unusedPair) [B, X] ∧ ¬ AgreeOn (up unused) (up unusedPair) [C, B, X] ∧
    asked (up unused) C [B, X] [] = .need 1 ∧ asked (up unusedPair) C [B, X] [] = .need 2 ∧
    asked (up unused) C [] [] = .ok [false] [] [] ∧ asked (up unusedPair) C [] [] = .need 2 :=
  ⟨agree_of_passes (d := 2) (by decide +kernel), not_agree_of_fails (d := 2) (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The wait of the longer client is the wait of the prefix, by the theorem. -/
example : asked (up unusedPair) C [B, X] [] = .need 2 := asked_waits _ C [] [B, X] gap_fails.2.2.2.2.2

/-- All tests that show the difference: those with `C`, and those with `Y` before `X`. -/
theorem unused_table : table 2 unused unusedPair [[B, C], [B, Y], [C], [C, B], [C, B, X], [C, B, X, Y], [C, B, Y],
    [C, B, Y, X], [Y], [Y, B], [Y, B, X]] = true := by decide +kernel

/-- The order of the events differs too, and so do the alternatives left after `C`. -/
theorem unused_events :
    asked (up unused) C [B, X] [true, false] = .ok [false, true, false] [⟨1, true⟩, ⟨2, false⟩] [] ∧
    asked (up unusedPair) C [B, X] [true, false] = .ok [false, false, true] [⟨2, true⟩, ⟨1, false⟩] [] ∧
    asked (up unused) C [] [true, false] = .ok [false] [] [true, false] ∧
    asked (up unusedPair) C [] [true, false] = .ok [false] [⟨2, true⟩] [false] := by decide +kernel

/-! ## A client with a choice of its own between the two demands -/

/-- The inner pair of the shared value. -/
abbrev inner : STm [.shared Three] Bits := .snd (.var .here)
/-- It demands `C`, makes a choice at the place 9, and demands `X`. -/
def between : STm [.shared Three] Bit := .andThen inner (.ite (.choice 9 (.lit false) (.lit true)) (.fst inner) (.fst inner))

/-- **The choice falls between the two demands and shows the state after `C`.** The test `C, X` doesn't tell these
programs apart, and this client does. So the basis needs `C` alone, though `C` is deleted in front of `X`. -/
theorem own_choice : AgreeOn (up unused) (up unusedPair) [C, X] ∧
    ¬ SAgree (.letS (up unused) between) (.letS (up unusedPair) between) ∧
    soutcome (srun (.letS (up unused) between) [false, true]) = .ok true [⟨9, false⟩, ⟨2, true⟩] [] ∧
    soutcome (srun (.letS (up unusedPair) between) [false, true]) = .ok false [⟨2, false⟩, ⟨9, true⟩] [] :=
  ⟨agree_of_passes (d := 1) (by decide +kernel), not_sagree [] (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## Independent siblings -/

/-- `(coin 1, (coin 2, coin 3))`. -/
def siblings : Tm [] Three := .pair (coin 1) (.pair (coin 2) (coin 3))
/-- The same with the coin at the place 2 tossed by the inner constructor. -/
def siblingsPair : Tm [] Three :=
  .pair (coin 1) (.choice 2 (.pair (.lit false) (coin 3)) (.pair (.lit true) (coin 3)))

theorem siblings_table : table 3 siblings siblingsPair [[B, C], [B, Y], [B, Y, X], [C], [C, B], [C, B, X],
    [C, B, X, Y], [C, B, Y], [C, B, Y, X], [Y], [Y, B], [Y, B, X], [Y, X], [Y, X, B]] = true := by decide +kernel

/-! ## A shared coin, and coins at one place -/

/-- `let x := coin; (x, (x, x))`. -/
def shared : Tm [] Three := .letS (coin 1) (.pair (.var .here) (.pair (.var .here) (.var .here)))
/-- `(coin, let x := coin; (x, x))`, with both coins at the place 1. -/
def sharedInside : Tm [] Three := .pair (coin 1) (.letS (coin 1) (.pair (.var .here) (.var .here)))
/-- `(coin, (coin, coin))`, all at the place 1. -/
def distinct : Tm [] Three := .pair (coin 1) (.pair (coin 1) (coin 1))

/-- One coin or two: whatever demands `B` and something of the inner pair. -/
theorem shared_table : table 2 shared sharedInside [[B, X], [B, X, Y], [B, Y], [B, Y, X], [C, B, X], [C, B, X, Y],
    [C, B, Y], [C, B, Y, X], [X, B], [X, B, Y], [X, Y, B], [Y, B], [Y, B, X], [Y, X, B]] = true := by decide +kernel

/-- One coin or two in the inner pair: whatever demands both of its bits. -/
theorem inside_table : table 3 sharedInside distinct [[B, X, Y], [B, Y, X], [C, B, X, Y], [C, B, Y, X], [X, B, Y],
    [X, Y], [X, Y, B], [Y, B, X], [Y, X], [Y, X, B]] = true := by decide +kernel

/-- **Independent coins at one place can be named in advance**: three names for them, or none. By `tight_iff` this holds
for every client. -/
theorem distinct_named {b : Ty} (u : STm [.shared Three] b) :
    SAgree (.letS (up distinct) u) (.letS (up (coins (.pair p (.pair q r)))) u) := by
  have h : table 3 distinct (coins (.pair p (.pair q r))) [] = true := by decide +kernel
  refine (tight_iff.mp fun l ls hn ht => ?_).1 u
  refine (table_iff h (l :: ls) (List.mem_filter.mpr ⟨mem_seqs Pos.mem_all hn ?_, ht⟩)).mpr List.not_mem_nil
  exact length_le_of_nodup hn fun x _ => x.mem_all

/-- info: 'Cleap.Trace.Seen.tight_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tight_iff
/-- info: 'Cleap.Trace.Seen.tightTests_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tightTests_iff
/-- info: 'Cleap.Trace.Seen.asked_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asked_early
/-- info: 'Cleap.Trace.Seen.asked_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asked_late
/-- info: 'Cleap.Trace.Seen.asked_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asked_waits
/-- info: 'Cleap.Tests.REP16Cases.distinct_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms distinct_named

end Cleap.Tests.REP16Cases
