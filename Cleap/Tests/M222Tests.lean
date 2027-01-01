import Cleap.Bridge.M222Later

/-!
# Cleap.Tests.M222Tests: `x = y, x + y = 2z + 1` by the theorem on sums, and the limits that it needs (step M222)

doc/TASK-LEAN-AFTER-1635.md M222; doc/reports/REPORT-M222.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M222Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M187Enough (oneSum_against)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M222Sum
open Cleap.Bridge.M222Later

inductive Ends where
  | no
  | yes (y : List Nat)
  | stopped
  deriving DecidableEq, Repr

def ends : Found → Ends
  | .no _ => .no
  | .yes y => .yes y
  | .stopped _ => .stopped

/-- What the command's search replies. -/
def reply (gs : List Con) (lim : Limits := commandLimits) : Ends := ends (Cleap.Bridge.M182Retry.look 3 gs lim ()).1

/-- What its first search replies. The command has a second one, with limits of its own, which would hide what a limit does. -/
def once (gs : List Con) (lim : Limits := commandLimits) : Ends := ends (Cleap.Bridge.M144Stops.look 3 gs lim ()).1

/-! ## The request -/

/-- `x = y`, `x + y = 2z + 1`. No unknown has a bound (`M213Tests.odd_free`). -/
def odd : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, -2], -1⟩, ⟨4, [-1, -1, 2], 1⟩]

/-- Fractions satisfy it, and no guard has a common divisor: neither the first round nor the division of the guards has the answer. -/
theorem odd_open : odd.map tight = odd ∧ ¬ Against (rowsOf odd) :=
  ⟨by decide, fun a => a (fun i => if i = 2 then 0 else 1) 2 (by decide) (fun i => by split <;> decide) (by decide)⟩

/-- **The sums that give nothing new**: where all unknowns grow together they grow for ever, or `x = y = 1/2, z = 0` has the value that a guard allows. Nine sums are left. -/
def spared : List Direction := [[(1, 0)], [(1, 1)], [(1, 2)], [(1, 0), (1, 1)], [(1, 0), (1, 2)], [(1, 1), (1, 2)], [(1, 0), (-1, 1)], [(-1, 0), (1, 1)], [(-1, 0), (-1, 1)]]

theorem odd_spared : ∀ d ∈ spared, Spared 3 (rowsOf odd) d := fun d hd => by
  have all : ∀ d ∈ spared, (sparedBy 3 (rowsOf odd) d [1, 1, 1] 0 || sparedBy 3 (rowsOf odd) d [1, 1, 0] 2) = true := by decide
  rcases Bool.or_eq_true_iff.mp (all d hd) with h | h
  · exact sparedBy_ok h
  · exact sparedBy_ok h

/-- **The largest values are `x - z ≤ 1/2` and `z - x ≤ -1/2`, so 0 and -1**, and these two contradict each other. Each part is a contradiction in fractions. -/
theorem odd_limited : Limited 3 (rowsOf odd) [([(1, 0), (-1, 2)], 0), ([(-1, 0), (1, 2)], -1)] spared where
  bound p hp := by
    have h0 : UnderSum (rowsOf odd) [(1, 0), (-1, 2)] 0 := (underSum_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 255) (by decide +kernel))
    have h1 : UnderSum (rowsOf odd) [(-1, 0), (1, 2)] (-1) := (underSum_iff (n := 3) (by decide)).mpr (oneSum_against (n := 3) (by decide) (pivots := 255) (by decide +kernel))
    cases hp with
    | head => exact ⟨by decide, h0⟩
    | tail _ hp => cases hp with
      | head => exact ⟨by decide, h1⟩
      | tail _ hp => cases hp
  spares := odd_spared
  against := oneSum_against (n := 3) (by decide) (pivots := 511) (by decide +kernel)

/-- **The command's limits have the room.** -/
theorem odd_room : Pairs 3 odd commandLimits 3 spared := by decide

/-- **The premise on the steps**: 1,776 are enough for the second half, and the first half leaves 1,996 of 2,000. This is a run of the first half, and it says nothing of the second one. -/
theorem odd_steps : stepsFor 3 (rowsOf odd) (cost spared (sumsOf 3)) = 1776 ∧ handed 3 odd commandLimits = 1996 := by decide +kernel

/-- **So the reply and the check of its evidence are known without a run of the second half.** -/
theorem odd_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 odd commandLimits ()).1 = .no D ∧ check 3 odd D = none :=
  Pairs.accepted (b := 3) (spared := spared) (by decide) (by rw [odd_open.1]; exact odd_limited) (by rw [odd_open.1]; obtain ⟨h1, h2⟩ := odd_steps; rw [h1, h2]; decide)

/-- The least limits that `Pairs` and the steps allow. -/
def least : Limits := { commandLimits with rounds := 2, pivots := 1780, facts := 13, archive := 18, caps := { commandLimits.caps with table := 121, rounds := 25, final := 121 } }

theorem odd_least : Pairs 3 odd least 3 spared ∧ handed 3 odd least = 1776 := by decide +kernel

theorem odd_least_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 odd least ()).1 = .no D ∧ check 3 odd D = none :=
  Pairs.accepted (b := 3) (spared := spared) (by decide) (by rw [odd_open.1]; exact odd_limited) (by rw [odd_open.1, odd_least.2, odd_steps.1]; decide)

/-! ## As written -/

/-- `3x = 3y`, `2x + 2y = 4z + 2`: divided, it is the same request. The evidence is for the guards as they are here. -/
def scaled : List Con := [⟨1, [3, -3, 0], 0⟩, ⟨2, [-3, 3, 0], 0⟩, ⟨3, [2, 2, -4], -2⟩, ⟨4, [-2, -2, 4], 2⟩]

theorem scaled_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 scaled commandLimits ()).1 = .no D ∧ check 3 scaled D = none := by
  have e : scaled.map tight = odd := by decide
  exact Pairs.accepted (b := 3) (by rw [e]; exact odd_room) (by rw [e]; exact odd_limited) (by rw [e]; obtain ⟨h1, h2⟩ := odd_steps; rw [h1, h2]; decide)

/-! ## The even neighbour -/

/-- `x = y`, `x + y = 2z`. -/
def even : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, -2], 0⟩, ⟨4, [-1, -1, 2], 0⟩]

/-- There is room, and a solution is found. -/
theorem even_yes : Pairs 3 even commandLimits 3 [] ∧ Sol even [0, 0, 0] ∧ reply even = .yes [0, 0, 0] := ⟨by decide, by unfold Sol; decide, by decide +kernel⟩

/-- So no limits of its sums, rounded down, contradict it. -/
theorem even_free (caps : List (Direction × Int)) (spared : List Direction) : ¬ Limited 3 (rowsOf even) caps spared := fun L => by
  have := L.none (gs := even) (by decide) [0, 0, 0]
  exact absurd this (by decide)

/-! ## Too few steps -/

/-- **With 18 steps in all the search stops, and with 19 it has the answer.** The theorem asks for 1,780. -/
theorem too_few : reply odd { commandLimits with pivots := 18 } = .stopped ∧ reply odd { commandLimits with pivots := 19 } = .no := by decide +kernel

/-- There the premise fails, and not the others. -/
theorem too_few_premise : Pairs 3 odd { commandLimits with pivots := 18 } 3 spared ∧ handed 3 odd { commandLimits with pivots := 18 } = 14 := by decide +kernel

/-! ## A lost fact -/

/-- **With places for the guards only, every new fact is left out**, and the search stops. Five places are enough, since a new fact takes the place of one that it implies. -/
theorem no_place : once odd { commandLimits with facts := 4 } = .stopped ∧ once odd { commandLimits with facts := 5 } = .no := by decide +kernel

/-- **Where a fact is pushed out to make room, it is lost**: the same five places aren't enough any more. So `Pairs.stays` can't be left out without more places. -/
theorem pushed_out : once odd { commandLimits with facts := 5, evict := true } = .stopped ∧ once odd { commandLimits with facts := 6, evict := true } = .no := by decide +kernel

/-- **Dropping what a new fact implies loses nothing and saves places**: without it, eight are needed. -/
theorem dropped : once odd { commandLimits with facts := 7, dominance := false } = .stopped ∧ once odd { commandLimits with facts := 8, dominance := false } = .no := by decide +kernel

/-- Too few lines for the proofs of the facts lose one as well. -/
theorem no_lines : once odd { commandLimits with archive := 5 } = .stopped ∧ once odd { commandLimits with archive := 6 } = .no := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M222Later.Pairs.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M222Later.Pairs.accepted

/-- info: 'Cleap.Bridge.M222Later.underSum_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M222Later.underSum_iff

/-- info: 'Cleap.Bridge.M222Steps.settle_decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M222Steps.settle_decides

/-- info: 'Cleap.Tests.M222Tests.odd_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms odd_no

/-- info: 'Cleap.Tests.M222Tests.scaled_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scaled_no

/-- info: 'Cleap.Tests.M222Tests.even_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms even_free

end Cleap.Tests.M222Tests
