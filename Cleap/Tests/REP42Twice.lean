import Cleap.Bridge.REP42Uses
import Cleap.Tests.REP21Calls
import Cleap.Tests.REP32Three

/-!
# Cleap.Tests.REP42Twice: a result demanded twice, and a piece run twice (step REP42)

doc/TASK-LEAN-AFTER-692.md; results in doc/reports/REPORT-REP42.md. The theorems are `uses_iff`, `fields_code` and
`again_iff_once` (`Cleap/Bridge/REP42Uses.lean`).

* Three pieces, each used in the two ways: with a choice of its own, reading `x`, and ignoring it (`two_ways`). Where
  the two ways differ, that says nothing about two pieces (`no_refutation`).
* **One test against one test: neither implies the other** (`shared_not_rerun`, `rerun_not_shared`).
* **All three shared tests imply the test with two runs, and none can be left out** (`three_give_rerun`). The test with
  two runs implies none of the three, and not `(y, x)` even with the other two (`rerun_gives_none`).
* `three_fields`: the 23 orders of step REP32 decide the clients that run the piece at each use. `crossed`: two pieces
  that leave a pair of fields in different states, and no client sees it.
-/

namespace Cleap.Tests.REP42Twice

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP5Independent (not_agree)
open Cleap.Tests.REP18Open Cleap.Tests.REP21Calls

/-! ## Three pieces, two ways to use them twice -/

/-- **A choice of its own**: demanded twice it is one toss, run twice it is two. **Reading `x`**: one toss either way.
**Ignoring `x`**, without a choice: none. -/
theorem two_ways :
    ¬ Agree (inEnv toss toss again) (calls toss toss rerun) ∧
    Agree (inEnv toss x again) (calls toss x rerun) ∧
    Agree (inEnv toss (.lit false) again) (calls toss (.lit false) rerun) :=
  ⟨not_agree [false] (by decide), agree_of_bound 1 (by decide), agree_of_bound 0 (by decide)⟩

example : outcome (run (inEnv toss toss again) [false, true]) = .ok (false, false) [⟨1, false⟩] [true] ∧
    outcome (run (calls toss toss rerun) [false, true]) = .ok (false, true) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (calls toss x rerun) [false, true]) = .ok (false, false) [⟨1, false⟩] [true] := by decide

/-- The toss, with a detour. -/
def detour : Piece := .letS toss (.ite (.var .here) (.lit false) (.lit true))

/-- **That one piece shows two behaviours is no difference between two pieces.** The toss and its detour agree under
every client of either kind, though for each of them the two ways differ. -/
theorem no_refutation :
    (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv toss toss t) (inEnv toss detour t)) ∧
    (∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls toss toss t) (calls toss detour t)) ∧
    ¬ Agree (inEnv toss toss again) (calls toss detour rerun) := by
  have h : ∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv toss toss t) (inEnv toss detour t) :=
    fun t => fixed_bits_iff.mp ⟨agree_of_bound 1 (by decide), agree_of_bound 2 (by decide), agree_of_bound 2 (by decide)⟩ t
  exact ⟨h, uses_iff.mp h, not_agree [false] (by decide)⟩

/-! ## One test against one test -/

/-- **A result demanded twice doesn't speak for two runs.** `x` is a coin, and the other piece is a coin of its own. -/
theorem shared_not_rerun : Agree (inEnv toss x again) (inEnv toss toss again) ∧
    ¬ Agree (calls toss x rerun) (calls toss toss rerun) := ⟨agree_of_bound 1 (by decide), two_calls⟩

/-- Two tosses, and `false`. -/
def tosses : Tm [] Bit := .ite toss (.ite toss (.lit false) (.lit false)) (.ite toss (.lit false) (.lit false))
/-- One toss of its own, dropped. -/
def drops : Piece := .ite toss (.lit false) (.lit false)

/-- **Nor do two runs speak for one.** `drops` tosses once in each run. `reads` asks for `x`, which makes both tosses
in the first run and none in the second. Two runs have the same two events; one run has one or two. -/
theorem rerun_not_shared : Agree (calls tosses drops rerun) (calls tosses reads rerun) ∧
    ¬ Agree (inEnv tosses drops again) (inEnv tosses reads again) :=
  ⟨agree_of_bound 2 (by decide), not_agree [false] (by decide)⟩

example : outcome (run (calls tosses drops rerun) [false, true]) = .ok (false, false) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (calls tosses reads rerun) [false, true]) = .ok (false, false) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (inEnv tosses drops again) [false, true]) = .ok (false, false) [⟨1, false⟩] [true] ∧
    outcome (run (inEnv tosses reads again) [false, true]) = .ok (false, false) [⟨1, false⟩, ⟨1, true⟩] [] := by decide

/-! ## The three shared tests against two runs -/

/-- The three tests of a bit beside a bit: `y`, `(x, y)` and `(y, x)`. -/
inductive Test : Type where
  | y | xy | yx
  deriving DecidableEq

/-- The two pieces agree in this test. -/
def Test.Passed (d : Tm [] Bit) (e e' : Piece) : Test → Prop
  | .y => Agree (inEnv d e askY) (inEnv d e' askY)
  | .xy => Agree (inEnv d e askXY) (inEnv d e' askXY)
  | .yx => Agree (inEnv d e askYX) (inEnv d e' askYX)

/-- **The strongest implication from shared tests to two runs**: a set of the three tests implies agreement under two
runs, for all environments and pieces, exactly if it has all three. -/
theorem three_give_rerun (S : Test → Bool) :
    (∀ (d : Tm [] Bit) (e e' : Piece), (∀ s, S s = true → s.Passed d e e') → Agree (calls d e rerun) (calls d e' rerun)) ↔
    ∀ s, S s = true := by
  constructor
  · intro h s
    refine Decidable.byContradiction fun hs => ?_
    cases s
    · exact twice_needs_y (h toss reads (.lit false) fun
        | .y, hy => (hs hy).elim | .xy, _ => needs_y.2.1 | .yx, _ => needs_y.2.2)
    · exact twice_needs_xy (h constant early late fun
        | .y, _ => needs_xy.1 | .xy, hy => (hs hy).elim | .yx, _ => needs_xy.2.2)
    · exact twice_needs_yx (h toss xFirst coinFirst fun
        | .y, _ => needs_yx.1 | .xy, _ => needs_yx.2.1 | .yx, hy => (hs hy).elim)
  · exact fun h d e e' hS => fixed_bits_all.mp ⟨hS .y (h _), hS .xy (h _), hS .yx (h _)⟩ rerun

/-- **Two runs imply none of the three tests**, and with the other two they still don't imply `(y, x)`. -/
theorem rerun_gives_none :
    (Agree (calls tosses drops rerun) (calls tosses reads rerun) ∧ ∀ s, ¬ Test.Passed tosses drops reads s) ∧
    (Agree (calls toss dropXC rerun) (calls toss dropCX rerun) ∧
      ∀ s, Test.Passed toss dropXC dropCX s ↔ s ≠ .yx) := by
  refine ⟨⟨rerun_not_shared.1, fun
    | .y => not_agree [false] (by decide)
    | .xy => not_agree [false, false] (by decide)
    | .yx => not_agree [false, false] (by decide)⟩, twice_is_not_enough.2.1, fun
    | .y => ⟨fun _ => nofun, fun _ => twice_is_not_enough.1⟩
    | .xy => ⟨fun _ => nofun, fun _ => agree_of_bound 2 (by decide)⟩
    | .yx => ⟨fun h => (not_agree [false, true] (by decide) h).elim, fun h => (h rfl).elim⟩⟩

/-! ## More than one field -/

open Cleap.Trace.Obs.FieldsEnv (SameOn order everywhere_iff)
open Cleap.Tests.REP29Three (needed_orders)
open Cleap.Tests.REP32Three (three_iff)

/-- **For three shared fields the 23 orders of step REP32 decide also the clients that run the piece at each use.** -/
theorem three_fields {d : Tm [] REP27Env.Fields} {e e' : REP29Three.Piece} :
    (∀ o ∈ needed_orders, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.code .bit, .shared REP27Env.Fields] b), Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) :=
  three_iff.trans uses_iff

/-- Two fields. Each tosses a coin and is `true` either way. -/
def pairOf : Tm [] Bits := .pair constant constant
/-- The first field, then the second; and the other way round. -/
def inOrder : Tm [.shared Bits] Bit := .ite (.fst (.var .here)) (.lit false) (.snd (.var .here))
def crossed : Tm [.shared Bits] Bit := .ite (.snd (.var .here)) (.lit false) (.fst (.var .here))

/-- **After one run the two environments differ**, since the first toss is that of the first field in one program and
that of the second in the other. **No client sees it**, however often it runs the piece and whatever it asks for. -/
theorem crossed_anyway {b : Ty} (t : Tm [.code Bit, .shared Bits] b) :
    Agree (.letS pairOf (.letN inOrder t)) (.letS pairOf (.letN crossed t)) :=
  uses_iff.mp (fun t => everywhere_iff.mp (by decide +kernel) t) t

/-- The same pieces, and fields that show their coins: one read after the result tells the pieces apart, and two runs
don't. -/
theorem crossed_shown :
    Agree (.letS (.pair toss toss) (.letN (.ite (.fst (.var .here)) (.ite (.snd (.var .here)) (.lit false) (.lit false))
        (.ite (.snd (.var .here)) (.lit false) (.lit false))) rerun))
      (.letS (.pair toss toss) (.letN (.ite (.snd (.var .here)) (.ite (.fst (.var .here)) (.lit false) (.lit false))
        (.ite (.fst (.var .here)) (.lit false) (.lit false))) rerun)) ∧
    ¬ Agree (.letS (.pair toss toss) (.letS (.ite (.fst (.var .here)) (.ite (.snd (.var .here)) (.lit false) (.lit false))
        (.ite (.snd (.var .here)) (.lit false) (.lit false))) (.pair (.var .here) (.fst (.var (.there .here))))))
      (.letS (.pair toss toss) (.letS (.ite (.snd (.var .here)) (.ite (.fst (.var .here)) (.lit false) (.lit false))
        (.ite (.fst (.var .here)) (.lit false) (.lit false))) (.pair (.var .here) (.fst (.var (.there .here)))))) :=
  ⟨agree_of_bound 2 (by decide), not_agree [false, true] (by decide)⟩

/-- info: 'Cleap.Trace.Obs.Uses.uses_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uses_iff
/-- info: 'Cleap.Trace.Obs.Uses.fields_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fields_code
/-- info: 'Cleap.Trace.Obs.Uses.again_iff_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms again_iff_once
/-- info: 'Cleap.Tests.REP42Twice.three_give_rerun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_give_rerun
/-- info: 'Cleap.Tests.REP42Twice.rerun_gives_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rerun_gives_none
/-- info: 'Cleap.Tests.REP42Twice.three_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_fields

end Cleap.Tests.REP42Twice
