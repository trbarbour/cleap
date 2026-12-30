import Cleap.Bridge.M205Lift

/-!
# Cleap.Tests.M205Tests: evidence about the divided guards on the guards as written (step M205)

doc/TASK-LEAN-AFTER-1508.md M205; doc/reports/REPORT-M205.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M205Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M66Width (Within checkWithin)
open Cleap.Bridge.M174Divide (tight lift divisions)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M205Lift

/-- What the first search finds in the divided rows, before the lift. -/
def before (n : Nat) (gs : List Con) : Derivation := match (Cleap.Bridge.M144Stops.look n (gs.map tight) commandLimits ()).1 with
  | .no D => D
  | _ => ⟨[], .row 0⟩

/-- **One example**: the evidence from the divided rows is accepted for them and refused for the written ones, and the lifted one is accepted there. Then the numbers of lines before and after. -/
def moved (n : Nat) (gs : List Con) : Bool × Bool × Bool × Nat × Nat :=
  let D := before n gs
  (check n (gs.map tight) D = none, check n gs D = none, check n gs (lift gs D) = none, D.lines.length, (lift gs D).lines.length)

/-! ## Half units -/

/-- `2 · x ≤ 1`, `1 ≤ 2 · x`. -/
def half : List Con := [⟨1, [2], -1⟩, ⟨2, [-2], 1⟩]

theorem half_moved : moved 1 half = (true, false, true, 1, 3) := by decide +kernel

/--
info: {
  lines :=
    [{ how := Rule.div 2 (Src.row 0), says := ([1], 0) }, { how := Rule.div 2 (Src.row 1), says := ([-1], 1) },
      { how := Rule.sum [(1, Src.line 0), (1, Src.line 1)], says := ([0], 1) }],
  last := Src.line 2 }
-/
#guard_msgs in
#eval lift half (before 1 half)

/-! ## Mixed signs -/

/-- `6 · x + 5 ≤ 10 · y`, `10 · y ≤ 4 · x + 1` and `y ≤ x + 3`, where the first two rows have the common divisor 2. Halves satisfy them. The last row is not needed. -/
def mixed : List Con := [⟨1, [6, -10], 5⟩, ⟨2, [-4, 10], -1⟩, ⟨3, [-1, 1], -3⟩]

theorem mixed_moved : moved 2 mixed = (true, false, true, 1, 3) := by decide +kernel

/-! ## A row of another width -/

/-- `half` and a row with two coefficients, which has a common divisor too. -/
def wide : List Con := half ++ [⟨3, [4, 6], -1⟩]

/-- **The malformed row is divided too, and that line would be refused.** No other line needs it, so it is left out, and the rest is accepted. This is why `lift_check` has no premise on the width. -/
theorem wide_moved : moved 1 wide = (true, false, true, 1, 3) ∧ check 1 wide (whole wide (before 1 wide)) = some (.line 2 (.width 2 2)) ∧ (divisions wide).length = 3 := by decide +kernel

/-- **Evidence that names it is refused**, before the lift and after. -/
theorem wide_named : check 1 (wide.map tight) ⟨[], .row 2⟩ = some (.last (.width 2 2)) ∧ check 1 wide (lift wide ⟨[], .row 2⟩) = some (.line 0 (.width 2 2)) := by decide +kernel

/-! ## A later round -/

/-- `3 · x = 3 · y`, `5 · x + 5 · y = 5`. The divided rows are step M196's `parity`: two halves satisfy them, so the first round has no answer. -/
def parity : List Con := [⟨1, [3, -3], 0⟩, ⟨2, [-3, 3], 0⟩, ⟨3, [5, 5], -5⟩, ⟨4, [-5, -5], 5⟩]

/-- **The evidence has a division of its own**, and the lift keeps it. -/
theorem parity_moved : moved 2 parity = (true, false, true, 3, 7) ∧ (before 2 parity).lines.any (·.how matches .div ..) = true := by decide +kernel

/-! ## Every reply -/

/-- The theorem needs no run of the search: whatever it says about these rows is accepted. -/
example (gs : List Con) : Accepted 2 gs (Cleap.Bridge.M182Retry.look 2 gs commandLimits ()).1 := command_accepted ..

/-- With step M196, a "no" and its evidence are known beforehand. -/
theorem half_accepted : ∃ D, (Cleap.Bridge.M182Retry.look 1 half commandLimits ()).1 = .no D ∧ check 1 half D = none :=
  (Cleap.Bridge.M196Round.command_room (by decide) (by decide)).accepted (Cleap.Bridge.M187Enough.oneSum_against (n := 1) (by decide) (pivots := 7) (by decide +kernel))

/-! ## Adverse controls -/

/-- **Without the premise nothing follows**: a wrong derivation stays wrong. -/
theorem wrong_stays : check 1 (half.map tight) ⟨[⟨.sum [(1, .row 0)], ([0], 1)⟩], .line 0⟩ ≠ none ∧ check 1 half (lift half ⟨[⟨.sum [(1, .row 0)], ([0], 1)⟩], .line 0⟩) ≠ none := by decide +kernel

/-- **The division has to be there**: the sum alone is wrong for the written rows. -/
theorem undivided : check 1 half ⟨[⟨.sum [(1, .row 1), (1, .row 0)], ([0], 1)⟩], .line 0⟩ = some (.line 0 (.differs ([0], 0))) := by decide +kernel

/-! ## A stop isn't a refusal

`2 ^ 200 · x + 1 ≤ 2 ^ 200 · y ≤ 2 ^ 200 · x + 1`: no whole numbers. -/

def big : List Con := [⟨1, [2 ^ 200, -(2 ^ 200)], 1⟩, ⟨2, [-(2 ^ 200), 2 ^ 200], -1⟩]

/-- The check with a limit on the length of the numbers. -/
def within (limit : Nat) (gs : List Con) (D : Derivation) : String := match checkWithin limit 2 gs D with
  | .made none => "accepted"
  | .made (some _) => "refused"
  | .wide _ => "stopped"

/-- Evidence with a factor of 201 bits: the first row is divided, and taken `2 ^ 200` times again. -/
def heavy : Derivation := ⟨[⟨.div (2 ^ 200) (.row 0), ([1, -1], 1)⟩, ⟨.sum [(2 ^ 200, .line 0), (1, .row 1)], ([0, 0], 2 ^ 200 - 1)⟩], .line 1⟩

/-- **The same accepted evidence is stopped by a limit of 128 bits**, and no limit turns it into a refusal (`M66Width.checkWithin_made`). -/
theorem stop_isnt_refusal : check 2 big heavy = none ∧ within 128 big heavy = "stopped" ∧ within 1024 big heavy = "accepted" ∧ within 128 big (lift big (before 2 big)) = "accepted" := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M205Lift.lift_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lift_check

/-- info: 'Cleap.Bridge.M205Lift.command_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms command_accepted

/-- info: 'Cleap.Bridge.M196Round.Room.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M196Round.Room.accepted

end Cleap.Tests.M205Tests
