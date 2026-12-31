import Cleap.Bridge.M213Second

/-!
# Cleap.Tests.M213Tests: parity by the theorem on two rounds, and the limits that it needs (step M213)

doc/TASK-LEAN-AFTER-1570.md M213; doc/reports/REPORT-M213.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M213Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M187Enough (oneSum_against)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M213Second

/-- What the command's search replies. -/
def reply (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Found := (Cleap.Bridge.M182Retry.look n gs lim ()).1

inductive Ends where
  | no
  | yes (y : List Nat)
  | stopped
  deriving DecidableEq, Repr

def ends : Found → Ends
  | .no _ => .no
  | .yes y => .yes y
  | .stopped _ => .stopped

/-- Whether the first half of the search, whose rounds the theorem is about, says no. -/
def half (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Bool :=
  match (Cleap.Bridge.M92Joint.firstPart n (gs.map tight) lim .none () ()).told with
  | .closed (.said (.replied (.excluded ..))) => true
  | _ => false

/-! ## Parity -/

/-- `x = y`, `x + y = 1`: step M196's example. -/
def parity : List Con := [⟨1, [1, -1], 0⟩, ⟨2, [-1, 1], 0⟩, ⟨3, [1, 1], -1⟩, ⟨4, [-1, -1], 1⟩]

/-- Two halves satisfy it, and no guard has a common divisor: neither the first round nor the division of the guards has the answer. -/
theorem parity_open : parity.map tight = parity ∧ ¬ Against (rowsOf parity) :=
  ⟨by decide, fun a => a (fun _ => 1) 2 (by decide) (fun _ => by decide) (by decide)⟩

/-- **The bounds are `x ≤ 1/2` and `y ≤ 1/2`, so 0 and 0**, and with them the guards have no solution. Each part is a contradiction in fractions. -/
theorem parity_rounded : Rounded 2 (rowsOf parity) [(0, 0), (1, 0)] where
  bound p hp := by
    have h0 : Under (rowsOf parity) 0 0 := (under_iff (n := 2) (by decide)).mpr (oneSum_against (n := 2) (by decide) (pivots := 31) (by decide +kernel))
    have h1 : Under (rowsOf parity) 1 0 := (under_iff (n := 2) (by decide)).mpr (oneSum_against (n := 2) (by decide) (pivots := 31) (by decide +kernel))
    cases hp with
    | head => exact ⟨by decide, h0⟩
    | tail _ hp => cases hp with
      | head => exact ⟨by decide, h1⟩
      | tail _ hp => cases hp
  against := oneSum_against (n := 2) (by decide) (pivots := 255) (by decide +kernel)

/-- **The command's limits have the room.** -/
theorem parity_room : Two 2 parity commandLimits 2 := by decide

/-- **So the reply and the check of its evidence are known without a run of the search.** -/
theorem parity_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 parity commandLimits ()).1 = .no D ∧ check 2 parity D = none :=
  Two.accepted (b := 2) (by decide) (by rw [parity_open.1]; exact parity_rounded)

/-- It is so for each request with these guards and enough of every limit, such as this one with the least that `Two` allows, and no cut. -/
def least : Limits := { commandLimits with rounds := 2, pivots := 346, facts := 6, divisors := 0, caps := { commandLimits.caps with table := 49, rounds := 13, final := 49 } }

theorem parity_least : Two 2 parity least 2 ∧ ends (reply 2 parity least) = .no := ⟨by decide, by
  obtain ⟨D, h, -⟩ := Two.accepted (n := 2) (gs := parity) (lim := least) (b := 2) (by decide) (by rw [parity_open.1]; exact parity_rounded)
  unfold reply; rw [h]; rfl⟩

/-- **The search as it runs**: the sum of the first and third guard is `2x ≤ 1`, a line of its own divides it, and the last sum has the contradiction. -/
theorem parity_lines : (match reply 2 parity with | .no D => D.lines.map (·.says) | _ => []) = [([2, 0], -1), ([1, 0], 0), ([0, 0], 1)] := by decide +kernel

/-! ## A neighbour with a solution -/

/-- `x = y`, `x + y = 2`. -/
def even : List Con := [⟨1, [1, -1], 0⟩, ⟨2, [-1, 1], 0⟩, ⟨3, [1, 1], -2⟩, ⟨4, [-1, -1], 2⟩]

/-- There is room, and the solution is found. -/
theorem even_yes : Two 2 even commandLimits 3 ∧ Sol even [1, 1] ∧ ends (reply 2 even) = .yes [1, 1] := ⟨by decide, by unfold Sol; decide, by decide +kernel⟩

/-- So its bounds, rounded down, never contradict it, whatever they are. -/
theorem even_free (caps : List (Nat × Nat)) : ¬ Rounded 2 (rowsOf even) caps := fun R => by
  have := R.none (gs := even) (by decide) [1, 1]
  exact absurd this (by decide)

/-! ## Where the division of the guards suffices, and where both are needed -/

/-- `2 · x ≤ 1`, `1 ≤ 2 · x`: the division alone. -/
def guards : List Con := [⟨1, [2], -1⟩, ⟨2, [-2], 1⟩]

/-- **The first round has it**, by step M196's theorem, and one round is enough. Before the division the guards have a solution in fractions. -/
theorem guards_no : ¬ Against (rowsOf guards) ∧ ∃ D, (Cleap.Bridge.M182Retry.look 1 guards { commandLimits with rounds := 1 } ()).1 = .no D ∧ check 1 guards D = none :=
  ⟨fun a => a (fun _ => 1) 2 (by decide) (fun _ => by decide) (by decide),
    Cleap.Bridge.M196Round.Room.accepted (by decide) (oneSum_against (n := 1) (by decide) (pivots := 7) (by decide +kernel))⟩

/-- Here `Rounded` holds without any bound. -/
theorem guards_none : Rounded 1 (rowsOf (guards.map tight)) [] := ⟨nofun, oneSum_against (n := 1) (by decide) (pivots := 7) (by decide +kernel)⟩

/-- `3x = 3y`, `2x + 2y = 2`: divided, it is parity, so it needs the division of the guards and that of the derived row. -/
def scaled : List Con := [⟨1, [3, -3], 0⟩, ⟨2, [-3, 3], 0⟩, ⟨3, [2, 2], -2⟩, ⟨4, [-2, -2], 2⟩]

theorem scaled_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 scaled commandLimits ()).1 = .no D ∧ check 2 scaled D = none :=
  Two.accepted (b := 2) (by decide) (by rw [show scaled.map tight = parity by decide]; exact parity_rounded)

/-! ## The limits, one by one

Each number is the first that is enough for parity's first half, with the command's other limits. `Two` asks for more. -/

theorem limit_rounds : half 2 parity { commandLimits with rounds := 1 } = false ∧ half 2 parity { commandLimits with rounds := 2 } = true := by decide +kernel

theorem limit_steps : half 2 parity { commandLimits with pivots := 6 } = false ∧ half 2 parity { commandLimits with pivots := 7 } = true := by decide +kernel

theorem limit_facts : half 2 parity { commandLimits with facts := 4 } = false ∧ half 2 parity { commandLimits with facts := 5 } = true := by decide +kernel

theorem limit_sums : half 2 parity { commandLimits with caps := { commandLimits.caps with rounds := 1 } } = false ∧ half 2 parity { commandLimits with caps := { commandLimits.caps with rounds := 2 } } = true := by
  decide +kernel

theorem limit_tables : half 2 parity { commandLimits with caps := { commandLimits.caps with table := 4 } } = false ∧ half 2 parity { commandLimits with caps := { commandLimits.caps with table := 5 } } = true := by
  decide +kernel

theorem limit_last : half 2 parity { commandLimits with caps := { commandLimits.caps with final := 1 } } = false ∧ half 2 parity { commandLimits with caps := { commandLimits.caps with final := 2 } } = true := by
  decide +kernel

/-- **No division of a fact is needed**: the bound's own row is divided when it is added. -/
theorem limit_divisions : half 2 parity { commandLimits with divisors := 0 } = true := by decide +kernel

/-! ## What two rounds of bounds don't have -/

/-- `x = y`, `x + y = 2z + 1`. -/
def odd : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, -2], -1⟩, ⟨4, [-1, -1, 2], 1⟩]

/-- **No unknown has a bound**, so that there is nothing to round down. -/
theorem odd_free (caps : List (Nat × Nat)) : ¬ Rounded 3 (rowsOf odd) caps := fun R => by
  -- `x = y = m + 1/2` and `z = m`, with an `m` for each unknown and bound.
  have none_ : ∀ j B, j < 3 → ¬ Under (rowsOf odd) j B := fun j B hj H => by
    have := H (fun i => if i = 2 then 2 * (B + 1) else 2 * (B + 1) + 1) 2 (by decide) (fun i => by split <;> omega) (by
      have e : rowsOf odd = [([1, -1, 0], 0), ([-1, 1, 0], 0), ([1, 1, -2], -1), ([-1, -1, 2], 1)] := rfl
      rw [e]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [Cleap.Bridge.M162Corner.side, Cleap.Bridge.M87Exact.view, Cleap.Bridge.M162Corner.place] <;> omega)
    split at this <;> omega
  cases caps with
  | nil => exact R.against (fun i => if i = 2 then 0 else 1) 2 (by decide) (fun i => by split <;> decide) (by decide)
  | cons p caps => exact none_ p.1 p.2 (R.bound p (.head _)).1 (R.bound p (.head _)).2

/-- **There the first half ends without an answer, and the second half has one**, from the bounds of sums. That is the next thing to prove. -/
theorem odd_later : half 3 odd = false ∧ ends (reply 3 odd) = .no := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M213Second.Two.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M213Second.Two.accepted

/-- info: 'Cleap.Bridge.M213Second.under_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M213Second.under_iff

/-- info: 'Cleap.Bridge.M213Replay.closes_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M213Replay.closes_lines

/-- info: 'Cleap.Tests.M213Tests.parity_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms parity_no

/-- info: 'Cleap.Tests.M213Tests.odd_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms odd_free

end Cleap.Tests.M213Tests
