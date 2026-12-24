import Cleap.Bridge.REP9Basis
import Cleap.Tests.REP5Independent
import Cleap.Tests.REP3Boundary

/-!
# Cleap.Tests.REP9Independent: none of the five tests can be left out (step REP9.3)

doc/TASK-LEAN-AFTER-476.md, REP9. `five_iff` (`Cleap/Bridge/REP9Basis.lean`) decides every client of a pair of bits that
can demand the constructor, the fields, or a sequence of them, with five tests: the whole pair, `p.1`, `p.2`, the
constructor alone (`seen`), and a shared pair whose second bit is asked for first. For each there are two programs here
that agree in the other four and differ in it. Four of the pairs are those of step REP5. The fifth is the diagonal of
step REP3.

All are programs of step C6. So the constructor test is needed for old programs, and only the client is new.
-/

namespace Cleap.Tests.REP9Independent

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Seen Cleap.Tests.TraceCount Cleap.Tests.REP3Boundary
  Cleap.Tests.REP5Independent

/-- Agreement from finitely many runs, for the extended language: those of the marked programs. -/
theorem sagree_of_bound {a : Ty} {e e' : STm [] a} (n : Nat) (h : agreeTo n (Seen.mark e) (Seen.mark e') = true) :
    SAgree e e' := agree_mark.mpr (agree_of_bound n h)

/-- One list at which the outcomes differ is enough. -/
theorem not_sagree {a : Ty} {e e' : STm [] a} (ks : List Bool)
    (h : soutcome (srun e ks) ≠ soutcome (srun e' ks)) : ¬ SAgree e e' := fun hA => h (hA ks)

/-- **Only `p.1` tells these apart**: `let x := false <|> false; (x, x)` and `(false, false <|> false)`. -/
theorem needs_fst : SAgree (up both) (up second) ∧ ¬ SAgree (.fst (up both)) (.fst (up second)) ∧
    SAgree (.snd (up both)) (.snd (up second)) ∧ SAgree (.seen (up both)) (.seen (up second)) ∧
    SAgree (.letS (up both) sbackward) (.letS (up second) sbackward) :=
  ⟨agree_up.mpr REP5Independent.needs_fst.1, fun h => REP5Independent.needs_fst.2.1 (agree_up.mp h),
    agree_up.mpr REP5Independent.needs_fst.2.2.1, sagree_of_bound 0 (by decide),
    agree_up.mpr REP5Independent.needs_fst.2.2.2⟩

/-- **Only `p.2` tells these apart.** -/
theorem needs_snd : SAgree (up both) (up first) ∧ SAgree (.fst (up both)) (.fst (up first)) ∧
    ¬ SAgree (.snd (up both)) (.snd (up first)) ∧ SAgree (.seen (up both)) (.seen (up first)) ∧
    SAgree (.letS (up both) sbackward) (.letS (up first) sbackward) :=
  ⟨agree_up.mpr REP5Independent.needs_snd.1, agree_up.mpr REP5Independent.needs_snd.2.1,
    fun h => REP5Independent.needs_snd.2.2.1 (agree_up.mp h), sagree_of_bound 0 (by decide),
    agree_up.mpr REP5Independent.needs_snd.2.2.2⟩

/-- `(x; false, x then y)` and `(x; false, y then x)`, with two coins at one place. -/
def wholeOne : Tm [] Bits := coins (.pair (drop x) (andThen x y))
def wholeTwo : Tm [] Bits := coins (.pair (drop x) (andThen y x))

/-- **Only the whole pair tells these apart.** -/
theorem needs_whole : ¬ SAgree (up wholeOne) (up wholeTwo) ∧ SAgree (.fst (up wholeOne)) (.fst (up wholeTwo)) ∧
    SAgree (.snd (up wholeOne)) (.snd (up wholeTwo)) ∧ SAgree (.seen (up wholeOne)) (.seen (up wholeTwo)) ∧
    SAgree (.letS (up wholeOne) sbackward) (.letS (up wholeTwo) sbackward) :=
  ⟨fun h => REP5Independent.needs_whole.1 (agree_up.mp h), agree_up.mpr REP5Independent.needs_whole.2.1,
    agree_up.mpr REP5Independent.needs_whole.2.2.1, sagree_of_bound 0 (by decide),
    agree_up.mpr REP5Independent.needs_whole.2.2.2⟩

/-- **Only the reverse order tells these apart**: `(x then y, x; false)` and `(y then x, x; false)`. -/
theorem needs_backward : SAgree (up inOrder) (up outOfOrder) ∧ SAgree (.fst (up inOrder)) (.fst (up outOfOrder)) ∧
    SAgree (.snd (up inOrder)) (.snd (up outOfOrder)) ∧ SAgree (.seen (up inOrder)) (.seen (up outOfOrder)) ∧
    ¬ SAgree (.letS (up inOrder) sbackward) (.letS (up outOfOrder) sbackward) :=
  ⟨agree_up.mpr REP5Independent.needs_backward.1, agree_up.mpr REP5Independent.needs_backward.2.1,
    agree_up.mpr REP5Independent.needs_backward.2.2.1, sagree_of_bound 0 (by decide),
    fun h => REP5Independent.needs_backward.2.2.2 (agree_up.mp h)⟩

/-- **Only the constructor alone tells these apart**: `let x := coin; (x, x)` and the choice of the two diagonal
pairs. -/
theorem needs_seen : SAgree (up p4) (up diagonal) ∧ SAgree (.fst (up p4)) (.fst (up diagonal)) ∧
    SAgree (.snd (up p4)) (.snd (up diagonal)) ∧ ¬ SAgree (.seen (up p4)) (.seen (up diagonal)) ∧
    SAgree (.letS (up p4) sbackward) (.letS (up diagonal) sbackward) :=
  ⟨sagree_of_bound 1 (by decide), sagree_of_bound 1 (by decide), sagree_of_bound 1 (by decide),
    not_sagree [] (by decide), sagree_of_bound 1 (by decide)⟩

/-- **The four tests of step REP5 aren't enough** when a client can demand the constructor, though they decide every
client of step C6. -/
theorem four_fail : ¬ ∀ e e' : STm [] Bits, SAgree e e' ∧ SAgree (.fst e) (.fst e') ∧ SAgree (.snd e) (.snd e') ∧
    SAgree (.letS e sbackward) (.letS e' sbackward) → ∀ {b : Ty} (t : STm [.shared Bits] b),
      SAgree (.letS e t) (.letS e' t) := fun h =>
  not_sagree (e := .letS (up p4) (.seen the)) (e' := .letS (up diagonal) (.seen the)) [] (by decide)
    (h _ _ ⟨needs_seen.1, needs_seen.2.1, needs_seen.2.2.1, needs_seen.2.2.2.2⟩ _)

/-- The same when the client runs the program at each use. -/
theorem four_fail_rerun : ¬ SAgree (.letN (up p4) (.seen (.call .here))) (.letN (up diagonal) (.seen (.call .here))) :=
  not_sagree [] (by decide)

/-! ## A prefix isn't what is left of a completed run

The two diagonal programs have the same completed runs: the same values, events and lists of alternatives, in every one
of the four tests. After the prefix that ends at the constructor, one has made no choice and the other has made one. -/

/-- **All completed runs agree and a prefix doesn't.** -/
theorem prefix_lost : (∀ ks, soutcome (srun (up p4) ks) = soutcome (srun (up diagonal) ks)) ∧
    asked (up p4) .con [] [true] = .ok [false] [] [true] ∧
    asked (up diagonal) .con [] [true] = .ok [false] [⟨1, true⟩] [] ∧
    asked (up diagonal) .con [] [] = .need 1 :=
  ⟨needs_seen.1, by decide, by decide, by decide⟩

/-- **To go on after the constructor**: a client that demands it, makes a choice of its own at the place 2, and then
reads the first bit. -/
def onwards : STm [.shared Bits] Bit := (STm.andThen the (.ite (.choice 2 (.lit false) (.lit true)) (.fst the) (.fst the)))
/-- The same without the constructor. -/
def direct : STm [.shared Bits] Bit := .ite (.choice 2 (.lit false) (.lit true)) (.fst the) (.fst the)

/-- **The order of the events shows the demand**: the client's own choice comes before the pair's, or after it. Without
the demand of the constructor nothing tells the two programs apart. -/
theorem onwards_tells : asked (up p4) .con [] [] = .ok [false] [] [] ∧
    soutcome (srun (.letS (up p4) onwards) [false, true]) = .ok true [⟨2, false⟩, ⟨1, true⟩] [] ∧
    soutcome (srun (.letS (up diagonal) onwards) [false, true]) = .ok false [⟨1, false⟩, ⟨2, true⟩] [] ∧
    SAgree (.letS (up p4) direct) (.letS (up diagonal) direct) :=
  ⟨by decide, by decide, by decide, sagree_of_bound 2 (by decide)⟩

theorem constant_run (e : STm [] Bits) (ks : List Bool) :
    soutcome (srun (.letS e (.lit false)) ks) = .ok false [] ks := by
  obtain ⟨k, hk⟩ : ∃ k, (STm.letS e (.lit false)).cost .nil = k + 2 :=
    ⟨(STm.letS e (.lit false)).cost .nil - 2, by simp only [STm.cost]; omega⟩
  unfold srun
  rw [hk]
  rfl

/-- **To demand the constructor isn't to return a constant**: the constant agrees for all programs. -/
theorem constant_blind : (∀ e e' : STm [] Bits, SAgree (.letS e (.lit false)) (.letS e' (.lit false))) ∧
    ¬ SAgree (.letS (up diagonal) (.lit false)) (.letS (up diagonal) (.seen the)) :=
  ⟨fun e e' ks => (constant_run e ks).trans (constant_run e' ks).symm, not_sagree [] (by decide)⟩

/-! ## The number of tests -/

/-- The full list has 1 test for a bit and 15 for a pair of bits, of which `five_iff` keeps five. -/
theorem how_many : (stests .bit).length = 1 ∧ (stests Bits).length = 15 := by decide

/-- info: 'Cleap.Trace.Seen.five_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_iff
/-- info: 'Cleap.Trace.Seen.stests_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stests_iff
/-- info: 'Cleap.Trace.Seen.run_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_mark
/-- info: 'Cleap.Trace.Seen.outcome_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outcome_up
/-- info: 'Cleap.Trace.Seen.asked_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asked_again
/-- info: 'Cleap.Trace.Seen.asked_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asked_known
/-- info: 'Cleap.Tests.REP9Independent.four_fail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_fail

end Cleap.Tests.REP9Independent
