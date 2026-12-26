import Cleap.Bridge.REP49Uses
import Cleap.Tests.REP42Twice

/-!
# Cleap.Tests.REP49Envs: two pieces, each in an environment of its own (step REP49)

doc/TASK-LEAN-AFTER-726.md; results in doc/reports/REPORT-REP49.md. The theorems are `envs_iff` and `envs_bits_iff`
(`Cleap/Bridge/REP49Uses.lean`).

* **`needs_x`**: with two environments the test of `x` alone is needed. **`four_needed`**: so is each of the four.
* The environments that the brief asks for: a constant field (`constant_field`), a coin that the piece shares with `x`,
  and a coin of its own (`shared_or_own`).
* Two environments that are written differently and use different numbers, and no client sees it (`swapped_unseen`).
* The converse, by a client that runs the piece once and shares that run (`run_once_shared`, `x_needed_by_runs`).
* Controls: two ways to use one program (`use_modes`), and clients that aren't shown `x` (`hidden_x`).
-/

namespace Cleap.Tests.REP49Envs

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP5Independent (not_agree)
open Cleap.Tests.REP18Open Cleap.Tests.REP21Calls Cleap.Tests.REP42Twice

/-- **Four finite tests, and every client of both kinds agrees.** -/
theorem all_clients {d d' : Tm [] Bit} {e e' : Piece} (h₀ : Agree d d') (h : Agree (inEnv d e askY) (inEnv d' e' askY))
    (h' : Agree (inEnv d e askXY) (inEnv d' e' askXY)) (h'' : Agree (inEnv d e askYX) (inEnv d' e' askYX)) :
    (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv d e t) (inEnv d' e' t)) ∧
    ∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls d e t) (calls d' e' t) :=
  have all : ∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv d e t) (inEnv d' e' t) :=
    fun t => envs_bits_iff.mp ⟨h₀, h, h', h''⟩ t
  ⟨all, envs_iff.mp all⟩

/-! ## The test of `x` alone -/

/-- `true`, after a coin that is dropped. -/
def tossed : Piece := .ite toss (.lit true) (.lit true)

/-- **The three tests of a common environment aren't enough for two.** In one program `x` is `true` and the piece
tosses a coin. In the other `x` tosses that coin and the piece reads `x`. Only `x` alone tells them apart: no toss, or
one. -/
theorem needs_x : ¬ Agree (.lit true) constant ∧
    Agree (inEnv (.lit true) tossed askY) (inEnv constant x askY) ∧
    Agree (inEnv (.lit true) tossed askXY) (inEnv constant x askXY) ∧
    Agree (inEnv (.lit true) tossed askYX) (inEnv constant x askYX) :=
  ⟨not_agree [] (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide)⟩

/-- Two runs tell them apart as well: two tosses, or one. -/
theorem x_needed_by_runs : ¬ Agree (calls (.lit true) tossed rerun) (calls constant x rerun) :=
  not_agree [false] (by decide)

example : outcome (run (calls (.lit true) tossed rerun) [false, true]) = .ok (true, true) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (calls constant x rerun) [false, true]) = .ok (true, true) [⟨1, false⟩] [true] := by decide

/-- The four tests. -/
inductive Test₄ : Type where
  | x | y | xy | yx
  deriving DecidableEq

/-- The two programs agree in this test. -/
def Test₄.Passed (d d' : Tm [] Bit) (e e' : Piece) : Test₄ → Prop
  | .x => Agree d d'
  | .y => Agree (inEnv d e askY) (inEnv d' e' askY)
  | .xy => Agree (inEnv d e askXY) (inEnv d' e' askXY)
  | .yx => Agree (inEnv d e askYX) (inEnv d' e' askYX)

/-- **None of the four can be left out**, even if only the one client matters that runs the piece twice: a set of the
four implies agreement under two runs, for all environments and pieces, exactly if it has all four. -/
theorem four_needed (S : Test₄ → Bool) :
    (∀ (d d' : Tm [] Bit) (e e' : Piece), (∀ s, S s = true → s.Passed d d' e e') →
      Agree (calls d e rerun) (calls d' e' rerun)) ↔
    ∀ s, S s = true := by
  constructor
  · intro h s
    refine Decidable.byContradiction fun hs => ?_
    cases s
    · exact x_needed_by_runs (h _ _ _ _ fun
        | .x, hx => (hs hx).elim | .y, _ => needs_x.2.1 | .xy, _ => needs_x.2.2.1 | .yx, _ => needs_x.2.2.2)
    · exact twice_needs_y (h toss toss reads (.lit false) fun
        | .x, _ => .refl _ | .y, hy => (hs hy).elim | .xy, _ => needs_y.2.1 | .yx, _ => needs_y.2.2)
    · exact twice_needs_xy (h constant constant early late fun
        | .x, _ => .refl _ | .y, _ => needs_xy.1 | .xy, hy => (hs hy).elim | .yx, _ => needs_xy.2.2)
    · exact twice_needs_yx (h toss toss xFirst coinFirst fun
        | .x, _ => .refl _ | .y, _ => needs_yx.1 | .xy, _ => needs_yx.2.1 | .yx, hy => (hs hy).elim)
  · exact fun h d d' e e' hS => (all_clients (hS .x (h _)) (hS .y (h _)) (hS .xy (h _)) (hS .yx (h _))).2 rerun

/-! ## Constant field, shared coin, coin of its own -/

/-- `false`, by a detour without a choice. -/
def falsehood : Tm [] Bit := .letS (.lit true) (.ite (.var .here) (.lit true) (.lit false))
/-- `not (not x)`. -/
def doubleNot : Piece := .letS readsNot (.ite (.var .here) (.lit true) (.lit false))

/-- **A constant field**, given in two ways, with a piece that reads it and one that doesn't: no client sees a
difference. -/
theorem constant_field :
    (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b),
      Agree (inEnv (.lit false) x t) (inEnv falsehood (.lit false) t)) ∧
    ∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls (.lit false) x t) (calls falsehood (.lit false) t) :=
  all_clients (agree_of_bound 0 (by decide)) (agree_of_bound 0 (by decide)) (agree_of_bound 0 (by decide))
    (agree_of_bound 0 (by decide))

/-- The toss, in an environment of its own. -/
def tossDetour : Tm [] Bit := .letS toss (.ite (.var .here) (.lit false) (.lit true))

/-- **A coin that the piece shares with `x`**, in two environments: no client sees a difference. **A coin of its own**
instead is told apart from it by `(x, y)`, and by two runs, though `x` and `y` alone agree. -/
theorem shared_or_own :
    ((∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv toss x t) (inEnv tossDetour doubleNot t)) ∧
      ∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls toss x t) (calls tossDetour doubleNot t)) ∧
    Agree toss tossDetour ∧ Agree (inEnv toss x askY) (inEnv tossDetour toss askY) ∧
    ¬ Agree (inEnv toss x askXY) (inEnv tossDetour toss askXY) ∧
    ¬ Agree (calls toss x rerun) (calls tossDetour toss rerun) :=
  ⟨all_clients (agree_of_bound 1 (by decide)) (agree_of_bound 1 (by decide)) (agree_of_bound 1 (by decide))
    (agree_of_bound 1 (by decide)), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide),
    not_agree [false] (by decide), not_agree [false] (by decide)⟩

/-- Two tosses and `false`, as `tosses`. The coin that is made second is asked for first. -/
def tossesSwapped : Tm [] Bit := .letS toss (.letS toss (.ite (.var .here)
  (.ite (.var (.there .here)) (.lit false) (.lit false)) (.ite (.var (.there .here)) (.lit false) (.lit false))))

/-- **The two environments may use different numbers and ask in another order**, as long as no client sees it: here two
tosses for `x`, and a piece that asks for `x` before or after a toss of its own, dropped. -/
theorem swapped_unseen : tosses.sites ≠ tossesSwapped.sites ∧
    (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv tosses drops t) (inEnv tossesSwapped drops t)) ∧
    ∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls tosses drops t) (calls tossesSwapped drops t) :=
  ⟨by decide, all_clients (agree_of_bound 2 (by decide)) (agree_of_bound 3 (by decide)) (agree_of_bound 3 (by decide))
    (agree_of_bound 3 (by decide))⟩

/-! ## The converse -/

/-- **A client that runs the piece once and keeps the result** sees what one that shares the result sees. So clients
that run the piece at each use tell apart whatever the others do. Here the two tosses of `rerun` become one. -/
theorem run_once_shared :
    Agree (inEnv toss toss again) (calls toss toss (.letS (.call .here) (.pair (.var .here) (.var .here)))) ∧
    ¬ Agree (inEnv toss toss again) (calls toss toss rerun) ∧
    ∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), ∃ t' : Tm [.code Bit, .shared Bit] b,
      ∀ (d : Tm [] Bit) (e : Piece), Agree (inEnv d e t) (calls d e t') :=
  ⟨agree_of_bound 1 (by decide), not_agree [false] (by decide), fun t => run_once t⟩

/-! ## Controls -/

/-- **Two ways to use one program are no difference between two.** The toss shared and the toss run again differ, and
the toss agrees with itself in another environment under every client of either kind. -/
theorem use_modes : ¬ Agree (inEnv toss toss again) (calls tossDetour toss rerun) ∧
    (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv toss toss t) (inEnv tossDetour toss t)) ∧
    ∀ {b : Ty} (t : Tm [.code Bit, .shared Bit] b), Agree (calls toss toss t) (calls tossDetour toss t) :=
  ⟨not_agree [false] (by decide), all_clients (agree_of_bound 1 (by decide)) (agree_of_bound 1 (by decide))
    (agree_of_bound 2 (by decide)) (agree_of_bound 2 (by decide))⟩

/-- **The clients must see `x`.** To those that share the result and never ask for `x`, a program is the closed program
`let x := d; e`. All of them can agree, and two runs still differ. -/
theorem hidden_x :
    (∀ {b : Ty} (t : Tm [.shared Bit] b), Agree (.letS (.letS toss x) t) (.letS (.letS toss toss) t)) ∧
    ¬ Agree (calls toss x rerun) (calls toss toss rerun) :=
  have one : tests Bit = [⟨Bit, .var .here⟩] := rfl
  ⟨(tests_iff.mp fun t ht => by
    rw [one] at ht
    cases List.mem_singleton.mp ht
    exact agree_of_bound 1 (by decide)).1, two_calls⟩

/-- info: 'Cleap.Trace.Obs.Uses.envs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms envs_iff
/-- info: 'Cleap.Trace.Obs.Uses.envs_bits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms envs_bits_iff
/-- info: 'Cleap.Tests.REP49Envs.needs_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms needs_x
/-- info: 'Cleap.Tests.REP49Envs.four_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_needed
/-- info: 'Cleap.Tests.REP49Envs.shared_or_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared_or_own
/-- info: 'Cleap.Tests.REP49Envs.hidden_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hidden_x

end Cleap.Tests.REP49Envs
