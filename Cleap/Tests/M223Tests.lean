import Cleap.Bridge.M223Rounds

/-!
# Cleap.Tests.M223Tests: parity at two rounds, a request for three, one with an unbounded unknown, and where the limits end it (step M223)

doc/TASK-LEAN-AFTER-1635.md M223; doc/reports/REPORT-M223.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M223Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M213Fact (Under)
open Cleap.Bridge.M213Second (Rounded side_cap)
open Cleap.Bridge.M223Rounds
open Cleap.Bridge.NegFind (Found commandLimits)

inductive Ends where
  | no
  | yes (y : List Nat)
  | stopped
  deriving DecidableEq, Repr

/-- How the command's search ends. -/
def ends (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Ends :=
  match (Cleap.Bridge.M182Retry.look n gs lim ()).1 with
  | .no _ => .no
  | .yes y => .yes y
  | .stopped _ => .stopped

/-- Whether the first half of the search, whose rounds the theorem is about, says no. -/
def half (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Bool :=
  match (Cleap.Bridge.M92Joint.firstPart n (gs.map tight) lim .none () ()).told with
  | .closed (.said (.replied (.excluded ..))) => true
  | _ => false

/-- The command's limits with this many rounds. -/
def rounds (r : Nat) : Limits := { commandLimits with rounds := r }

/-! ## Two rounds: parity -/

/-- `x = y`, `x + y = 1`. -/
def parity : List Con := [⟨1, [1, -1], 0⟩, ⟨2, [-1, 1], 0⟩, ⟨3, [1, 1], -1⟩, ⟨4, [-1, -1], 1⟩]

/-- **Step M213's example is the case of one level.** -/
theorem parity_chain : Chain 2 (rowsOf parity) [[(0, 0), (1, 0)]] := Chain.of_check (pivots := 63) _ (by decide) (by decide +kernel)

theorem parity_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 parity commandLimits ()).1 = .no D ∧ check 2 parity D = none :=
  Levels.accepted (b := 2) (levels := [[(0, 0), (1, 0)]]) (by decide) (by rw [show parity.map tight = parity by decide]; exact parity_chain)

/-- The steps that are enough are 69 now, and step M213 needed 346. -/
theorem parity_steps : stepsBy 2 parity 1000 0 1 = 69 ∧ Levels 2 parity { rounds 2 with pivots := 69 } 2 1 ∧ ¬ Levels 2 parity { rounds 2 with pivots := 68 } 2 1 := by decide

/-! ## Three rounds -/

/-- `3x = 4y + 2`, `x + y ≤ 8`, `x + 1 ≤ 2y`. -/
def third : List Con := [⟨1, [3, -4], -2⟩, ⟨2, [-3, 4], 2⟩, ⟨3, [1, 1], -8⟩, ⟨4, [1, -2], 1⟩]

/-- **First `x ≤ 34/7` and `y ≤ 22/7`, so 4 and 3. Then `y ≤ 5/2`, so 2.** With that the guards have no solution in fractions. -/
theorem third_chain : Chain 2 (rowsOf third) [[(0, 4), (1, 3)], [(1, 2)]] := Chain.of_check (pivots := 255) _ (by decide) (by decide +kernel)

/-- The guards hold for `x = 4`, `y = 5/2`, and so do all bounds of the first level: **one level has no contradiction**, whichever bounds it takes. -/
theorem third_one (caps : List (Nat × Nat)) : ¬ Rounded 2 (rowsOf third) caps := fun R => by
  refine R.against (fun i => if i = 0 then 8 else 5) 2 (by decide) (fun i => by split <;> decide) fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact (by decide : ∀ r ∈ rowsOf third, Cleap.Bridge.M162Corner.side (fun i => if i = 0 then 8 else 5) 2 r ≤ 0) r hr
  · obtain ⟨⟨j, B⟩, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hj, H⟩ := R.bound _ hp
    have h := H (fun i => if i = 0 then 34 else 22) 7 (by decide) (fun i => by split <;> decide) (by decide)
    rw [side_cap hj]
    dsimp only at h ⊢
    split at h <;> omega

/-- **The command's limits have the room for three rounds.** -/
theorem third_room : Levels 2 third commandLimits 4 2 := by decide

/-- **So the reply and the check of its evidence are known without a run of the search.** -/
theorem third_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 third commandLimits ()).1 = .no D ∧ check 2 third D = none :=
  Levels.accepted (b := 4) (levels := [[(0, 4), (1, 3)], [(1, 2)]]) (by decide) (by rw [show third.map tight = third by decide]; exact third_chain)

/-- **And it does take three rounds**: with two the first half of the search ends without an answer. -/
theorem third_rounds : half 2 third (rounds 2) = false ∧ half 2 third (rounds 3) = true := by decide +kernel

/-- The least limits that the theorem allows. -/
def least : Limits := { commandLimits with rounds := 3, pivots := 818, facts := 15, caps := { commandLimits.caps with table := 265, rounds := 85, final := 265 } }

theorem third_least : Levels 2 third least 4 2 ∧ half 2 third least = true ∧ ¬ Levels 2 third { least with rounds := 2 } 4 2 ∧ ¬ Levels 2 third { least with pivots := 817 } 4 2 ∧
    ¬ Levels 2 third { least with facts := 14 } 4 2 ∧ ¬ Levels 2 third { least with caps := { least.caps with table := 264 } } 4 2 ∧ ¬ Levels 2 third { least with caps := { least.caps with rounds := 84 } } 4 2 ∧
    ¬ Levels 2 third { least with caps := { least.caps with final := 264 } } 4 2 :=
  ⟨by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `x + y ≤ 10` in its place: `x = 6`, `y = 4` is a solution. -/
def near : List Con := [⟨1, [3, -4], -2⟩, ⟨2, [-3, 4], 2⟩, ⟨3, [1, 1], -10⟩, ⟨4, [1, -2], 1⟩]

/-- **There the limits have the room as well, and no levels of bounds make a contradiction.** -/
theorem near_yes : Levels 2 near commandLimits 4 2 ∧ ends 2 near = .yes [6, 4] ∧ ∀ levels, ¬ Chain 2 (rowsOf near) levels :=
  ⟨by decide, by decide +kernel, fun levels c => Chain.whole levels c (fun i => if i = 0 then 6 else 4) (fun i => by split <;> decide) (by decide)⟩

/-! ## An unknown without a bound -/

/-- Parity and `x ≤ z`. Nothing holds `z` from above. -/
def loose : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, 0], -1⟩, ⟨4, [-1, -1, 0], 1⟩, ⟨5, [1, 0, -1], 0⟩]

theorem loose_free (B : Nat) : ¬ Under (rowsOf loose) 2 B := fun H => by
  have := H (fun i => if i = 2 then 2 * (B + 1) else 1) 2 (by decide) (fun i => by split <;> omega) (by
    have e : rowsOf loose = [([1, -1, 0], 0), ([-1, 1, 0], 0), ([1, 1, 0], -1), ([-1, -1, 0], 1), ([1, 0, -1], 0)] := rfl
    rw [e]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [Cleap.Bridge.M162Corner.side, Cleap.Bridge.M87Exact.view, Cleap.Bridge.M162Corner.place] <;> omega)
  rw [ite_eq_left rfl] at this
  omega

/-- **The level leaves `z` out, and that is all.** The search tries `z`, finds no bound and goes on. -/
theorem loose_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 loose commandLimits ()).1 = .no D ∧ check 3 loose D = none :=
  Levels.accepted (b := 2) (levels := [[(0, 0), (1, 0)]]) (by decide)
    (by rw [show loose.map tight = loose by decide]; exact Chain.of_check (pivots := 255) _ (by decide) (by decide +kernel))

/-- `third` and `x ≤ z`: three rounds, each with an unknown that has no bound. -/
def third_loose : List Con := [⟨1, [3, -4, 0], -2⟩, ⟨2, [-3, 4, 0], 2⟩, ⟨3, [1, 1, 0], -8⟩, ⟨4, [1, -2, 0], 1⟩, ⟨5, [1, 0, -1], 0⟩]

def wide : Limits := { commandLimits with pivots := 10024, caps := { commandLimits.caps with rounds := 153 } }

/-- **Here the theorem asks for more than the command has**, 153 bits for the sums and 10,024 steps. With these limits it holds. -/
theorem third_loose_no : ¬ Levels 3 third_loose commandLimits 4 2 ∧ ∃ D, (Cleap.Bridge.M182Retry.look 3 third_loose wide ()).1 = .no D ∧ check 3 third_loose D = none :=
  ⟨by decide, Levels.accepted (b := 4) (levels := [[(0, 4), (1, 3)], [(1, 2)]]) (by decide)
    (by rw [show third_loose.map tight = third_loose by decide]; exact Chain.of_check (pivots := 1023) _ (by decide) (by decide +kernel))⟩

/-- The run itself doesn't need them. -/
theorem third_loose_run : half 3 third_loose (rounds 2) = false ∧ half 3 third_loose (rounds 3) = true := by decide +kernel

/-! ## Four rounds: the first obstruction -/

/-- `2y = 3x + 6`, `4 ≤ 2x + y ≤ 9`. -/
def fourth : List Con := [⟨1, [-3, 2], -6⟩, ⟨2, [3, -2], 6⟩, ⟨3, [2, 1], -9⟩, ⟨4, [-2, -1], 4⟩]

/-- **No choice of `b` gives the theorem its room at the command's limits**, for a third level of any request with two or more unknowns. -/
theorem fourth_out (b : Nat) : ¬ Levels 2 fourth commandLimits b 3 := no_third (by decide) (by decide) (by decide)

/-- **But the command's first half does answer this one, in its fourth round.** So what ends the theorem is its estimate of the numbers, and not the search. -/
theorem fourth_run : half 2 fourth (rounds 3) = false ∧ half 2 fourth (rounds 4) = true := by decide +kernel

theorem fourth_chain : Chain 2 (rowsOf fourth) [[(0, 1), (1, 5)], [(1, 4)], [(0, 0)]] := Chain.of_check (pivots := 1023) _ (by decide) (by decide +kernel)

/-- With 265 bits for the sums of a round and 2,873 steps the theorem has it: any number of rounds is a matter of the limits alone. -/
theorem fourth_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 fourth { commandLimits with pivots := 2873, caps := { commandLimits.caps with rounds := 265 } } ()).1 = .no D ∧ check 2 fourth D = none :=
  Levels.accepted (b := 4) (levels := [[(0, 1), (1, 5)], [(1, 4)], [(0, 0)]]) (by decide) (by rw [show fourth.map tight = fourth by decide]; exact fourth_chain)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M223Rounds.Levels.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M223Rounds.Levels.accepted

/-- info: 'Cleap.Bridge.M223Rounds.Chain.of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M223Rounds.Chain.of_check

/-- info: 'Cleap.Bridge.M223Rounds.no_third' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M223Rounds.no_third

/-- info: 'Cleap.Tests.M223Tests.third_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms third_no

/-- info: 'Cleap.Tests.M223Tests.third_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms third_one

/-- info: 'Cleap.Tests.M223Tests.fourth_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fourth_no

end Cleap.Tests.M223Tests
