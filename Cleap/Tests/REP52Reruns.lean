import Cleap.Bridge.REP52Decide
import Cleap.Tests.REP42Twice

/-!
# Cleap.Tests.REP52Reruns: two runs, and the result before `x` (step REP52)

doc/TASK-LEAN-AFTER-726.md; results in doc/reports/REPORT-REP52.md. The theorem is `two_tests`
(`Cleap/Bridge/REP52Decide.lean`): `rerun` and `(y, x)` decide every client of one bit.

* The separating pairs of steps REP18, REP21 and REP42 again, as controls (`neither_alone`, `rerun_and_two`).
* **`which`**: of the four tests `rerun`, `y`, `(x, y)` and `(y, x)`, a set decides every client exactly if it has
  `(y, x)` and, beside it, either `rerun` or both others.
* `lopsided`: two pieces, with branches of unequal length in `x` and in the pieces, that two runs don't tell apart,
  though one run ends in one after two tosses and in the other after four.
* `mixed`: a private and a shared choice. Two short checks settle all clients. `misplaced` is its control.
* `thrice_misses`: three runs instead of two don't replace `(y, x)`.
-/

namespace Cleap.Tests.REP52Reruns

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.Reruns (two_tests)
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP5Independent (not_agree)
open Cleap.Tests.REP18Open Cleap.Tests.REP21Calls Cleap.Tests.REP42Twice

/-- No client of either kind tells the two pieces apart. -/
def Same (d : Tm [] Bit) (e e' : Piece) : Prop :=
  (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv d e t) (inEnv d e' t)) ∧
  ∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls d e t) (calls d e' t)

/-- The theorem, in the words of the tests of step REP42. -/
theorem both_decide {d : Tm [] Bit} {e e' : Piece} :
    (Agree (calls d e rerun) (calls d e' rerun) ∧ Agree (inEnv d e askYX) (inEnv d e' askYX)) ↔ Same d e e' := two_tests

/-! ## The earlier separating pairs -/

/-- **Neither test is enough alone.** Two runs miss a coin tossed before `x` or after it; `(y, x)` misses which toss is
the last one of the result. -/
theorem neither_alone :
    (Agree (calls toss dropXC rerun) (calls toss dropCX rerun) ∧
      ¬ Agree (inEnv toss dropXC askYX) (inEnv toss dropCX askYX)) ∧
    (Agree (inEnv toss reads askYX) (inEnv toss (.lit false) askYX) ∧
      ¬ Agree (calls toss reads rerun) (calls toss (.lit false) rerun)) :=
  ⟨⟨twice_is_not_enough.2.1, not_agree [false, true] (by decide)⟩, needs_y.2.2, twice_needs_y⟩

/-- **Nor do two runs, `y` and `(x, y)` together replace `(y, x)`.** -/
theorem rerun_and_two : Agree (calls toss dropXC rerun) (calls toss dropCX rerun) ∧
    Agree (inEnv toss dropXC askY) (inEnv toss dropCX askY) ∧
    Agree (inEnv toss dropXC askXY) (inEnv toss dropCX askXY) ∧
    ¬ Same toss dropXC dropCX :=
  ⟨twice_is_not_enough.2.1, twice_is_not_enough.1, agree_of_bound 2 (by decide),
    fun h => neither_alone.1.2 (h.1 askYX)⟩

/-- The pair of step REP42 that two runs don't tell apart: the new test does. -/
example : Agree (calls tosses drops rerun) (calls tosses reads rerun) ∧
    ¬ Agree (inEnv tosses drops askYX) (inEnv tosses reads askYX) :=
  ⟨rerun_not_shared.1, not_agree [false, false] (by decide)⟩

/-! ## Which sets of tests decide -/

/-- The four tests: two runs, and the three of a shared result. -/
inductive Probe : Type where
  | rerun
  | shared (s : Test)
  deriving DecidableEq

def Probe.Passed (d : Tm [] Bit) (e e' : Piece) : Probe → Prop
  | .rerun => Agree (calls d e Uses.rerun) (calls d e' Uses.rerun)
  | .shared s => s.Passed d e e'

/-- **The sets that decide every client**: `(y, x)`, and beside it two runs or both `y` and `(x, y)`. -/
theorem which (S : Probe → Bool) :
    (∀ (d : Tm [] Bit) (e e' : Piece), (∀ s, S s = true → s.Passed d e e') → Same d e e') ↔
    S (.shared .yx) = true ∧ (S .rerun = true ∨ (S (.shared .y) = true ∧ S (.shared .xy) = true)) := by
  constructor
  · intro h
    have hyx : S (.shared .yx) = true := Decidable.byContradiction fun hs => rerun_and_two.2.2.2 (h _ _ _ fun
      | .rerun, _ => rerun_and_two.1
      | .shared .y, _ => rerun_and_two.2.1
      | .shared .xy, _ => rerun_and_two.2.2.1
      | .shared .yx, hy => (hs hy).elim)
    refine ⟨hyx, Decidable.byContradiction fun hs => ?_⟩
    have hr : S .rerun ≠ true := fun hr => hs (.inl hr)
    refine hs (.inr ⟨Decidable.byContradiction fun hy => ?_, Decidable.byContradiction fun hxy => ?_⟩)
    · exact needs_y.1 ((h toss reads (.lit false) fun
        | .rerun, hr' => (hr hr').elim
        | .shared .y, hy' => (hy hy').elim
        | .shared .xy, _ => needs_y.2.1
        | .shared .yx, _ => needs_y.2.2).1 askY)
    · exact needs_xy.2.1 ((h constant early late fun
        | .rerun, hr' => (hr hr').elim
        | .shared .y, _ => needs_xy.1
        | .shared .xy, hxy' => (hxy hxy').elim
        | .shared .yx, _ => needs_xy.2.2).1 askXY)
  · rintro ⟨hyx, hr | ⟨hy, hxy⟩⟩ d e e' h
    · exact both_decide.mp ⟨h .rerun hr, h (.shared .yx) hyx⟩
    · have all : ∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv d e t) (inEnv d e' t) :=
        fun t => fixed_bits_iff.mp ⟨h (.shared .y) hy, h (.shared .xy) hxy, h (.shared .yx) hyx⟩ t
      exact ⟨all, uses_iff.mp all⟩

/-! ## Branches of unequal length -/

/-- One toss or two, and then `t`. (In this language `.ite c t t'` is `t` if `c` is `false`.) -/
def oneOrTwo {Γ : Ctx} (t : Tm Γ Bit) : Tm Γ Bit := .ite toss t (.ite toss t t)

/-- `x` does that twice, and is `false`. -/
def uneven : Tm [] Bit := oneOrTwo (oneOrTwo (.lit false))
/-- One toss or two of its own. -/
def ownUneven : Piece := oneOrTwo (.lit false)

/-- **Two runs don't show where the first one ends**, also with branches of unequal length: the first piece tosses once
or twice in each run, the second has all the tosses of `x` in its first run and none in its second. The result before
`x` shows it. -/
theorem lopsided : Agree (calls uneven ownUneven rerun) (calls uneven reads rerun) ∧
    ¬ Agree (inEnv uneven ownUneven askYX) (inEnv uneven reads askYX) :=
  ⟨agree_of_bound 4 (by decide), not_agree [false, false] (by decide)⟩

example : outcome (run (inEnv uneven ownUneven askY) [true, true, true, true]) =
      .ok false [⟨1, true⟩, ⟨1, true⟩] [true, true] ∧
    outcome (run (inEnv uneven reads askY) [true, true, true, true]) =
      .ok false [⟨1, true⟩, ⟨1, true⟩, ⟨1, true⟩, ⟨1, true⟩] [] := by decide

/-! ## A private and a shared choice -/

/-- `x` is one toss or two. -/
def longer : Tm [] Bit := .ite toss (.lit true) toss
/-- A coin of its own when `x` is `true`; and the same with a detour, in which the coin is bound before `x` is read. -/
def private₁ : Piece := .ite x (.lit false) toss
def private₂ : Piece :=
  .letS toss (.ite (.var (.there .here)) (.lit false) (.ite (.var .here) (.lit false) (.lit true)))
/-- The control: the coin is tossed before `x` is read. -/
def private₃ : Piece := .ite toss (.ite x (.lit false) (.lit false)) x

/-- **Two checks settle every client**, however often it runs the piece. Each run tosses the private coin again, and
`x` is tossed once. -/
theorem mixed : Same longer private₁ private₂ :=
  both_decide.mp ⟨agree_of_bound 4 (by decide), agree_of_bound 3 (by decide)⟩

example : outcome (run (calls longer private₁ rerun) [true, true, false, true]) =
    .ok (false, true) [⟨1, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨1, true⟩] [] := by decide

/-- **The control**: a private coin in the wrong place is seen, by each of the two tests. -/
theorem misplaced : ¬ Agree (calls longer private₁ rerun) (calls longer private₃ rerun) ∧
    ¬ Agree (inEnv longer private₁ askYX) (inEnv longer private₃ askYX) :=
  ⟨not_agree [true, false] (by decide), not_agree [true, false] (by decide)⟩

/-- **A private choice isn't a shared one**: `x`, and a coin of its own. Both tests see it. -/
theorem own_or_shared : ¬ Agree (calls toss x rerun) (calls toss toss rerun) ∧
    ¬ Agree (inEnv toss x askYX) (inEnv toss toss askYX) := ⟨two_calls, not_agree [false] (by decide)⟩

/-! ## Three runs -/

/-- The piece runs three times. -/
def thrice : Tm [.code Bit, .shared Bit] (.pair Bit (.pair Bit Bit)) := .pair (.call .here) rerun

/-- **Three runs don't replace `(y, x)` either.** -/
theorem thrice_misses : Agree (calls toss dropXC thrice) (calls toss dropCX thrice) ∧ ¬ Same toss dropXC dropCX :=
  ⟨agree_of_bound 4 (by decide), rerun_and_two.2.2.2⟩

/-- info: 'Cleap.Trace.Obs.Reruns.two_tests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Trace.Obs.Reruns.two_tests
/-- info: 'Cleap.Tests.REP52Reruns.which' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms which
/-- info: 'Cleap.Tests.REP52Reruns.lopsided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lopsided
/-- info: 'Cleap.Tests.REP52Reruns.mixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixed
/-- info: 'Cleap.Tests.REP52Reruns.thrice_misses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms thrice_misses

end Cleap.Tests.REP52Reruns
