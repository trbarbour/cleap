import Cleap.Bridge.M196Round

/-!
# Cleap.Tests.M196Tests: what one round finds, and the first limits that stop it (step M196)

doc/TASK-LEAN-AFTER-1440.md M196; doc/reports/REPORT-M196.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M196Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M25Box (Row rowsOf)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M187Enough (oneSum_against)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M196Round

/-- What the command's search replies. -/
def reply (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Found := (Cleap.Bridge.M182Retry.look n gs lim ()).1

/-- What step M144's search replies to these rows as they are, in one round. -/
def once (n : Nat) (gs : List Con) : Found := (Cleap.Bridge.M144Stops.look n gs { commandLimits with rounds := 1 } ()).1

def isNo : Found → Bool
  | .no _ => true
  | _ => false

/-! ## An ordinary contradiction in fractions -/

/-- `x + y ≤ 3`, `4 ≤ x + y`. -/
def full : List Con := [⟨1, [1, 1], -3⟩, ⟨2, [-1, -1], 4⟩]

theorem full_against : Against (rowsOf full) := oneSum_against (n := 2) (by decide) (pivots := 15) (by decide +kernel)

/-- **The reply is known without a run of the search.** -/
theorem full_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 full commandLimits ()).1 = .no D := (command_room (by decide) (by decide)).command (against_tight full_against)

/-! ## A half -/

/-- `2 · x ≤ 1`, `1 ≤ 2 · x`. -/
def half : List Con := [⟨1, [2], -1⟩, ⟨2, [-2], 1⟩]

/-- `x ≤ 0`, `1 ≤ x`. -/
theorem half_tight : half.map tight = [⟨1, [1], 0⟩, ⟨2, [-1], 1⟩] := by decide

/-- **A half satisfies the rows as they are written, and nothing satisfies the divided ones.** So `against_tight` has no converse, and the theorem on the command speaks of the divided rows. -/
theorem half_gap : ¬ Against (rowsOf half) ∧ Against (rowsOf (half.map tight)) :=
  ⟨fun a => a (fun _ => 1) 2 (by decide) (fun _ => by decide) (by decide), oneSum_against (n := 1) (by decide) (pivots := 7) (by decide +kernel)⟩

/-- One round on the rows as they are written doesn't say no, under any limits. -/
theorem half_once {lim : Limits} (h : lim.rounds = 1) {D : Cleap.Bridge.M23Round.Derivation} : (Cleap.Bridge.M144Stops.look 1 half lim ()).1 ≠ .no D :=
  fun e => half_gap.1 (one_against (by decide) h e)

/-- The command divides first, so its first round has it. -/
theorem half_no : ∃ D, (Cleap.Bridge.M182Retry.look 1 half commandLimits ()).1 = .no D := (command_room (by decide) (by decide)).command half_gap.2

/-! ## A half that the division of single rows doesn't remove -/

/-- `x = y`, `x + y = 1`. -/
def parity : List Con := [⟨1, [1, -1], 0⟩, ⟨2, [-1, 1], 0⟩, ⟨3, [1, 1], -1⟩, ⟨4, [-1, -1], 1⟩]

/-- No row has a common divisor, and two halves satisfy all of them. -/
theorem parity_open : parity.map tight = parity ∧ ¬ Against (rowsOf parity) :=
  ⟨by decide, fun a => a (fun _ => 1) 2 (by decide) (fun _ => by decide) (by decide)⟩

/-- **So the first round can't have it, although there is room.** The later rounds find it with a division of a derived row. -/
theorem parity_later : Room 2 parity commandLimits ∧ (¬ ∃ D, (Cleap.Bridge.M144Stops.look 2 parity { commandLimits with rounds := 1 } ()).1 = .no D) ∧ isNo (reply 2 parity) = true :=
  ⟨command_room (by decide) (by decide), fun ⟨_, h⟩ => parity_open.2 (one_against (by decide) rfl h), by decide +kernel⟩

/-! ## A narrow gap -/

/-- `2000 · a + 1 ≤ 2000 · t ≤ 2000 · a + 1999`. -/
def gap : List Con := [⟨1, [2000, -2000], 1⟩, ⟨2, [-2000, 2000], -1999⟩]

theorem gap_no : ¬ Against (rowsOf gap) ∧ ∃ D, (Cleap.Bridge.M182Retry.look 2 gap commandLimits ()).1 = .no D :=
  ⟨fun a => a (fun j => if j = 1 then 1 else 0) 2 (by decide) (fun j => by split <;> decide) (by decide),
    (command_room (by decide) (by decide)).command (oneSum_against (n := 2) (by decide) (pivots := 15) (by decide +kernel))⟩

/-! ## No premise can go -/

/-- **Width**: a row that says `1 ≤ 0` without a coefficient for the unknown. There is no answer. -/
theorem narrow : Against (rowsOf [⟨1, [], 1⟩]) ∧ isNo (reply 1 [⟨1, [], 1⟩]) = false := ⟨fun _ h hh _ hr => by
  have : 1 * h + 0 ≤ 0 := hr ([], 1) (.head _)
  omega, by decide +kernel⟩

/-- **Steps**: none are allowed. -/
theorem no_steps : isNo (reply 2 full { commandLimits with pivots := 0 }) = false := by decide +kernel

/-- **Rounds**: none are allowed. -/
theorem no_rounds : isNo (reply 2 full { commandLimits with rounds := 0 }) = false := by decide +kernel

/-- `1 ≤ m · x + (m + 1) · y ≤ 0` -/
def long (m : Int) : List Con := [⟨1, [-m, -(m + 1)], 1⟩, ⟨2, [m, m + 1], 0⟩]

theorem long_against : Against (rowsOf (long (2 ^ 600))) := oneSum_against (n := 2) (by decide) (pivots := 15) (by decide +kernel)

/-- **The size of the numbers, with the command's own limits**: a contradiction of four unknowns and rows, and no answer. The first step would need more than 1,024 bits. This is the first limit beside the steps. -/
theorem long_stopped : isNo (reply 2 (long (2 ^ 600))) = false ∧
    (match (Cleap.Bridge.M76Loop.Meter.plain 1024).solve 2000 (Cleap.Bridge.M30Bound.start 2 (Cleap.Bridge.M46Allow.initial (long (2 ^ 600))).facts) () with
      | .error (.step (.long k), _) => k | _ => 0) = 1203 := ⟨by decide +kernel, by decide +kernel⟩

/-- **The last sum**: `full` with 1 bit for it, where the tables have 1,024. -/
theorem last_stopped : isNo (reply 2 full { commandLimits with caps := { commandLimits.caps with final := 1 } }) = false := by decide +kernel

/-- `Room` suffices and isn't needed: 200 bits are more than it allows for two unknowns, and there is an answer. -/
theorem room_enough : ¬ Room 2 (long (2 ^ 200)) commandLimits ∧ isNo (reply 2 (long (2 ^ 200))) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M196Round.Room.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M196Round.Room.one

/-- info: 'Cleap.Bridge.M196Round.Room.command' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M196Round.Room.command

/-- info: 'Cleap.Bridge.M196Round.against_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M196Round.against_none

/-- info: 'Cleap.Bridge.M196Round.command_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M196Round.command_room

end Cleap.Tests.M196Tests
