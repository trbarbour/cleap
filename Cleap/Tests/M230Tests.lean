import Cleap.Bridge.M230Rounds

/-!
# Cleap.Tests.M230Tests: four rounds at the command's limits, where the numbers of a sum come from, and the next obstruction (step M230)

doc/TASK-LEAN-AFTER-1702.md M230; doc/reports/REPORT-M230.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M230Tests

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round hiding check
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M92Joint (Limits Notes)
open Cleap.Bridge.M162Corner (Against side)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M213Fact (Under)
open Cleap.Bridge.M213Second (side_cap)
open Cleap.Bridge.M223Rounds
open Cleap.Bridge.M230Deep
open Cleap.Bridge.M230First (Ray)
open Cleap.Bridge.M230Rounds
open Cleap.Bridge.NegFind (commandLimits)

/-- How the first half of the search ends, whose rounds the theorem is about: whether it says no. -/
def half (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Bool :=
  match (Cleap.Bridge.M92Joint.firstPart n (gs.map tight) lim .none () ()).told with
  | .closed (.said (.replied (.excluded ..))) => true
  | _ => false

/-- The solution that the command's search finds, if there is one. -/
def found (n : Nat) (gs : List Con) : Option (List Nat) := match (Cleap.Bridge.M182Retry.look n gs commandLimits ()).1 with
  | .yes y => some y
  | _ => none

/-- The command's limits with this many rounds. -/
def rounds (r : Nat) : Limits := { commandLimits with rounds := r }

/-- The facts after so many rounds. -/
def factsAfter (n : Nat) (gs : List Con) (r : Nat) : List Row := (Cleap.Bridge.M92Joint.firstPart n (gs.map tight) (rounds r) .none () ()).ending.last.held.st.facts.map (·.2)

/-! ## Four rounds -/

/-- Step M223's example: `2y = 3x + 6`, `4 ≤ 2x + y ≤ 9`. -/
def fourth : List Con := [⟨1, [-3, 2], -6⟩, ⟨2, [3, -2], 6⟩, ⟨3, [2, 1], -9⟩, ⟨4, [-2, -1], 4⟩]

/-- First `x ≤ 12/7` and `y ≤ 39/7`, so 1 and 5. Then `y ≤ 9/2`, so 4. Then `x ≤ 2/3`, so 0. -/
theorem fourth_chain : Chain 2 (rowsOf fourth) [[(0, 1), (1, 5)], [(1, 4)], [(0, 0)]] := Chain.of_check (pivots := 1023) _ (by decide) (by decide +kernel)

/-- **The command's limits have the room for it**, where step M223's estimate had none (`M223Rounds.no_third`). -/
theorem fourth_room : Steady 2 fourth commandLimits 4 3 := by decide

/-- **So the reply and the check of its evidence are known without a run of the search**, for a request that needs four rounds. -/
theorem fourth_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 fourth commandLimits ()).1 = .no D ∧ Cleap.Bridge.M23Round.check 2 fourth D = none :=
  Steady.accepted (b := 4) (levels := [[(0, 1), (1, 5)], [(1, 4)], [(0, 0)]]) fourth_room (by rw [show fourth.map tight = fourth by decide]; exact fourth_chain)

theorem fourth_rounds : half 2 fourth (rounds 3) = false ∧ half 2 fourth (rounds 4) = true := by decide +kernel

/-- The least limits that the theorem allows. -/
def least : Limits := { commandLimits with rounds := 4, pivots := 1109, facts := 20, caps := { commandLimits.caps with table := 79, rounds := 79, final := 79 } }

theorem fourth_least : Steady 2 fourth least 4 3 ∧ half 2 fourth least = true ∧ ¬ Steady 2 fourth { least with rounds := 3 } 4 3 ∧ ¬ Steady 2 fourth { least with pivots := 1108 } 4 3 ∧
    ¬ Steady 2 fourth { least with facts := 19 } 4 3 ∧ ¬ Steady 2 fourth { least with caps := { least.caps with table := 78 } } 4 3 ∧ ¬ Steady 2 fourth { least with caps := { least.caps with rounds := 78 } } 4 3 ∧
    ¬ Steady 2 fourth { least with caps := { least.caps with final := 78 } } 4 3 :=
  ⟨by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Both halves of the step are needed**: with step M223's facts the steps are 2,873, and with its sizes a sum may have 265 bits. -/
theorem fourth_both : stepsBy 2 fourth 1000 0 3 = 2873 ∧ stepsTwo 2 fourth 1000 0 3 = 1109 ∧ longBy 2 4 2 = 265 ∧ longTwo 2 4 2 = 79 := by decide

/-- `2x + y ≤ 10` in its place: `x = 2`, `y = 6` is a solution. -/
def near : List Con := [⟨1, [-3, 2], -6⟩, ⟨2, [3, -2], 6⟩, ⟨3, [2, 1], -10⟩, ⟨4, [-2, -1], 4⟩]

theorem near_yes : Steady 2 near commandLimits 4 3 ∧ found 2 near = some [2, 6] ∧ ∀ levels, ¬ Chain 2 (rowsOf near) levels :=
  ⟨by decide, by decide +kernel, fun levels c => Chain.whole levels c (fun i => if i = 0 then 2 else 6) (fun i => by split <;> decide) (by decide)⟩

/-! ## A bound that falls -/

/-- **The bounds fall from round to round, and their rows stay as short.** The facts that each round adds: first both bounds and two cuts, then `y ≤ 4`, then `x ≤ 0`. No cut comes twice. -/
theorem falls : factsAfter 2 fourth 0 = rowsOf fourth ∧ factsAfter 2 fourth 1 = rowsOf fourth ++ [([1, 0], -1), ([0, 1], -5), ([-2, 1], -3), ([1, -1], 3)] ∧
    factsAfter 2 fourth 2 = factsAfter 2 fourth 1 ++ [([0, 1], -4)] ∧ factsAfter 2 fourth 3 = factsAfter 2 fourth 2 ++ [([1, 0], 0)] := by decide +kernel

/-- Ten facts can come from the cuts of these guards, in any number of rounds. Two do. Step M223 counts 18 after two rounds and 42 after three. -/
theorem falls_cuts : deeps fourth = 10 ∧ (List.range 4).map (cutsBy fourth 1000) = [0, 6, 18, 42] := by decide

/-- **Step M223's example of three rounds** is the case of two levels. -/
def third : List Con := [⟨1, [3, -4], -2⟩, ⟨2, [-3, 4], 2⟩, ⟨3, [1, 1], -8⟩, ⟨4, [1, -2], 1⟩]

theorem third_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 third commandLimits ()).1 = .no D ∧ Cleap.Bridge.M23Round.check 2 third D = none :=
  Steady.accepted (b := 4) (levels := [[(0, 4), (1, 3)], [(1, 2)]]) (.of_levels (by decide) (by decide)) (by rw [show third.map tight = third by decide]; exact Chain.of_check (pivots := 255) _ (by decide) (by decide +kernel))

/-! ## No first bound comes late -/

/-- `third` and `x ≤ z`. Nothing holds `z` from above. -/
def loose : List Con := [⟨1, [3, -4, 0], -2⟩, ⟨2, [-3, 4, 0], 2⟩, ⟨3, [1, 1, 0], -8⟩, ⟨4, [1, -2, 0], 1⟩, ⟨5, [1, 0, -1], 0⟩]

theorem loose_ray : Ray (rowsOf loose) 2 := ⟨fun i => if i = 2 then 1 else 0, fun i => by dsimp only; split <;> decide, by decide, by decide⟩

/-- **`z` has no bound after the first level either**, although `x` and `y` have new ones. The brief asked for a first bound that is delayed, and by `ray_level` and `no_late` there is none. -/
theorem loose_later (B : Nat) : ¬ Under (rowsOf loose ++ Cleap.Bridge.M213Second.capRows 3 [(0, 4), (1, 3)]) 2 B := by
  -- `x = 4`, `y = 5/2`, `z = 4` satisfies the guards and the bounds.
  have point : ∀ r ∈ rowsOf loose ++ Cleap.Bridge.M213Second.capRows 3 [(0, 4), (1, 3)], side (fun i => if i = 1 then 5 else 8) 2 r ≤ 0 := by decide
  have pos : ∀ k : Nat, (0 : Int) ≤ if k = 1 then 5 else 8 := fun k => by split <;> decide
  have under : ∀ p ∈ [(0, 4), (1, 3)], p.1 < 3 ∧ Under (rowsOf loose) p.1 p.2 := (Chain.of_check (n := 3) (pivots := 1023) [[(0, 4), (1, 3)], [(1, 2)]] (by decide) (by decide +kernel)).1
  exact ray_free (fun a => a _ 2 (by decide) pos point) (ray_level (fun a => a _ 2 (by decide) pos fun r hr => point r (List.mem_append_left _ hr)) under loose_ray)

/-! ## Numbers that cancel -/

/-- The largest numbers of one sum of a round, in absolute value. -/
structure Sizes where
  /-- Of the rows that are added. -/
  stored : Nat
  /-- Of such a row after its multiplication. -/
  product : Nat
  /-- Of the sum. -/
  sum : Nat
  /-- Of the sum after its division, which is the new fact. -/
  made : Nat
  deriving Repr, DecidableEq

def most (r : Row) : Nat := (r.2 :: r.1).foldl (fun m c => max m c.natAbs) 0

def sizesOf (n : Nat) (gs : List Con) (ls : List Line) (ps : List (Int × Src)) (d : Row → Nat) : Option Sizes :=
  let rows := ps.filterMap fun (m, s) => match Cleap.Bridge.M23Round.find n gs ls ls.length s with
    | .ok r => some (m, r)
    | .error _ => none
  match total n (Cleap.Bridge.M23Round.find n gs ls ls.length) ps with
  | .ok sum => some ⟨rows.foldl (fun a (_, r) => max a (most r)) 0, rows.foldl (fun a (m, r) => max a (m.natAbs * most r)) 0, most sum, most (if d sum ≤ 1 then sum else divide (d sum) sum)⟩
  | .error _ => none

/-- Each sum of the first half's rounds, in order. -/
def sums (n : Nat) (gs : List Con) : List Sizes :=
  let w : Notes Unit (List Sizes) := { Notes.none with
    start := fun _ s => s, op := fun _ s => s
    event := fun e l => match e with
      | .sum _ ls ps d => l ++ (sizesOf n (gs.map tight) ls ps d).toList
      | _ => l }
  (Cleap.Bridge.M92Joint.firstPart n (gs.map tight) commandLimits w () []).ending.last.events

/-- `20x ≤ 9y + 21`, `19y + 44 ≤ 42x`, `4 ≤ 2x + y`. In fractions `x = 3/2`, `y = 1` is the only solution. -/
def hidden : List Con := [⟨1, [20, -9], -21⟩, ⟨2, [-42, 19], 44⟩, ⟨3, [-2, -1], 4⟩]

/-- **The products have three digits and cancel**: `19 · (20, -9, -21) + 9 · (-42, 19, 44) = (2, 0, -3)`, and the fact is `x ≤ 1`. -/
theorem hidden_sums : (sums 2 hidden).take 2 = [⟨44, 399, 3, 1⟩, ⟨44, 441, 1, 1⟩] := by decide +kernel

/-- **So the size of the facts says too little.** No fact that is there or made in either round has a number of more than 6 bits. But with 6 bits for the sums of a round the first half has no answer. With the command's 128 it has. -/
theorem hidden_refused : (factsAfter 2 hidden 2).all (fun r => decide (most r < 2 ^ 6)) = true ∧
    half 2 hidden { commandLimits with caps := { commandLimits.caps with rounds := 6 } } = false ∧ half 2 hidden = true := by decide +kernel

/-- The theorem's estimate covers the products, with 43 bits for a sum of the first round. Its steps are 2,304, for the many cuts that coefficients like 42 could have. -/
theorem hidden_no : longTwo 2 7 0 = 43 ∧ ¬ Steady 2 hidden commandLimits 7 1 ∧
    ∃ D, (Cleap.Bridge.M182Retry.look 2 hidden { commandLimits with pivots := 2304 } ()).1 = .no D ∧ Cleap.Bridge.M23Round.check 2 hidden D = none :=
  ⟨by decide, by decide +kernel, Steady.accepted (b := 7) (levels := [[(0, 1), (1, 1)]]) (by decide +kernel)
    (by rw [show hidden.map tight = hidden by decide]; exact Chain.of_check (pivots := 255) _ (by decide) (by decide +kernel))⟩

/-- `10x ≤ 7y + 8`, `3y + 3 ≤ 4x`, `4 ≤ 2x + y`. -/
def hidden_small : List Con := [⟨1, [10, -7], -8⟩, ⟨2, [-4, 3], 3⟩, ⟨3, [-2, -1], 4⟩]

/-- The same with smaller numbers, for which the command's limits have the room. -/
theorem hidden_small_no : (sums 2 hidden_small).take 2 = [⟨10, 30, 3, 1⟩, ⟨10, 20, 1, 1⟩] ∧
    ∃ D, (Cleap.Bridge.M182Retry.look 2 hidden_small commandLimits ()).1 = .no D ∧ Cleap.Bridge.M23Round.check 2 hidden_small D = none :=
  ⟨by decide +kernel, Steady.accepted (b := 5) (levels := [[(0, 1), (1, 1)]]) (by decide)
    (by rw [show hidden_small.map tight = hidden_small by decide]; exact Chain.of_check (pivots := 255) _ (by decide) (by decide +kernel))⟩

/-! ## Five rounds: the steps are what is left -/

/-- `3y = 4x + 5`, `17 ≤ x + 5y`, `x ≤ 3`. -/
def fifth : List Con := [⟨1, [4, -3], 5⟩, ⟨2, [-4, 3], -5⟩, ⟨3, [-1, -5], 17⟩, ⟨4, [1, 0], -3⟩]

theorem fifth_rounds : half 2 fifth (rounds 4) = false ∧ half 2 fifth (rounds 5) = true := by decide +kernel

/-- **With four levels the numbers still need 79 bits, and only the steps are too many**: the theorem asks for 6,947, and the command has 2,000. With them it holds. -/
theorem fifth_no : longTwo 2 5 4 ≤ 128 ∧ ¬ Steady 2 fifth commandLimits 5 4 ∧
    ∃ D, (Cleap.Bridge.M182Retry.look 2 fifth { commandLimits with pivots := 6947 } ()).1 = .no D ∧ Cleap.Bridge.M23Round.check 2 fifth D = none :=
  ⟨by decide, by decide, Steady.accepted (b := 5) (levels := [[(0, 3), (1, 5)], [(0, 2)], [(1, 4)], [(0, 1)]]) (by decide)
    (by rw [show fifth.map tight = fifth by decide]; exact Chain.of_check (pivots := 4095) _ (by decide) (by decide +kernel))⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M230Rounds.Steady.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M230Rounds.Steady.accepted

/-- info: 'Cleap.Bridge.M230Rounds.Steady.of_levels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M230Rounds.Steady.of_levels

/-- info: 'Cleap.Bridge.M230Rounds.no_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M230Rounds.no_late

/-- info: 'Cleap.Bridge.M230Deep.owed_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M230Deep.owed_cut

/-- info: 'Cleap.Tests.M230Tests.fourth_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fourth_no

/-- info: 'Cleap.Tests.M230Tests.loose_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms loose_later

/-- info: 'Cleap.Tests.M230Tests.hidden_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hidden_refused

end Cleap.Tests.M230Tests
