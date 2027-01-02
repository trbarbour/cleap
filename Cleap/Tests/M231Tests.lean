import Cleap.Bridge.M231Rounds

/-!
# Cleap.Tests.M231Tests: `3x + 3 = 5y, x ≤ 3` needs the limits of pairs twice (step M231)

doc/TASK-LEAN-AFTER-1702.md M231; doc/reports/REPORT-M231.md. The kernel checks each statement here.
-/

namespace Cleap.Tests.M231Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round (Row check)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M92Joint (Limits Notes)
open Cleap.Bridge.M162Corner (side)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M222Later (handed sumsOf sparedBy sparedBy_ok)
open Cleap.Bridge.M222Sum
open Cleap.Bridge.M213Second (capRows)
open Cleap.Bridge.M223Rounds (Chain top)
open Cleap.Bridge.M231Rounds hiding capRows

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
def reply (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Ends := ends (Cleap.Bridge.M182Retry.look n gs lim ()).1

/-- What its first search replies. The command has a second one, with limits of its own, which would hide what a limit does. -/
def once (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Ends := ends (Cleap.Bridge.M144Stops.look n gs lim ()).1

/-- The second half alone: whether it has an answer, and the rows of its last facts. -/
def second (n : Nat) (gs : List Con) (lim : Limits := commandLimits) : Bool × List Row :=
  let E := Cleap.Bridge.M83Sums.secondHalf n gs lim.toLimits lim.early
  let x := Cleap.Bridge.M92Joint.rounds E n gs lim.caps.inner Notes.none lim.rounds lim.pivots lim.divisors none ⟨{ st := Cleap.Bridge.M51Retire.initial gs }, (), ()⟩
  ((x.told E lim.caps).answers, x.last.held.st.facts.map (·.row))

/-! ## The request -/

/-- `3x + 3 = 5y`, `x ≤ 3`. -/
def slant : List Con := [⟨1, [3, -5], 3⟩, ⟨2, [-3, 5], -3⟩, ⟨3, [1, 0], -3⟩]

theorem slant_tight : slant.map tight = slant := by decide

/-- **The first level.** In fractions `y` is between 3/5 and 12/5, and `x - y` between -3/5 and 3/5. So `-y ≤ -3/5` becomes `-y ≤ -1`, a limit below 0, and `x - y` has the limits 0 on both sides. -/
def first : List (Direction × Int) :=
  [([(1, 0)], 3), ([(1, 1)], 2), ([(-1, 0)], 0), ([(-1, 1)], -1), ([(1, 0), (1, 1)], 5), ([(1, 0), (-1, 1)], 0), ([(-1, 0), (1, 1)], 0), ([(-1, 0), (-1, 1)], -1)]

/-- **The second level.** Now `x = y`, so that `x` is 3/2, which gives `x ≤ 1` and `-x ≤ -2`. -/
def next : List (Direction × Int) := [([(1, 0)], 1), ([(-1, 0)], -2)]

theorem slant_levels : Levels 2 (rowsOf slant) [first, next] := Levels.of_check (pivots := 200) _ (by decide) (by decide +kernel)

/-- The guard has the limit of `x` already, at the point `(3, 12/5)`. -/
theorem slant_spared : ∀ d ∈ [[(1, 0)]], Spared 2 (rowsOf slant) d := fun d hd => by
  rw [List.mem_singleton.mp hd]; exact sparedBy_ok (y := [15, 12]) (h := 5) (by decide)

/-- **The command's limits have the room.** -/
theorem slant_room : Twice 2 slant commandLimits 4 first [[(1, 0)]] 1 := by decide

/-- **The steps**: 1,731 are enough, and the first half leaves 1,980 of 2,000. This is a run of the first half, and it says nothing of the second one. -/
theorem slant_steps : stepsOf 2 (top slant) (rowsOf slant) first [[(1, 0)]] 1 = 1731 ∧ handed 2 slant commandLimits = 1980 := by decide +kernel

/-- **So the reply and the check of its evidence are known without a run of the second half.** -/
theorem slant_no : ∃ D, (Cleap.Bridge.M182Retry.look 2 slant commandLimits ()).1 = .no D ∧ check 2 slant D = none :=
  Twice.accepted (b := 4) (caps := first) (spared := [[(1, 0)]]) (levels := [next]) (by rw [slant_tight]; exact slant_room) (by rw [slant_tight]; exact slant_levels)
    (by rw [slant_tight]; exact slant_spared) (by rw [slant_tight]; obtain ⟨h1, h2⟩ := slant_steps; show stepsOf _ _ _ _ _ 1 ≤ _; rw [h1, h2]; decide)

/-! ## One level isn't enough -/

/-- **No limits of one level contradict it**, whichever are chosen: `x = y = 3/2` is left. So step M222's theorem has nothing to say here. -/
theorem slant_once (caps : List (Direction × Int)) : ¬ Levels 2 (rowsOf slant) [caps] := fun ⟨h, a⟩ => by
  have all : ∀ d ∈ sumsOf 2, amount d (fun _ => 3) ≤ amount d (fun i => if i = 0 then 0 else 3) / 5 * 2 ∨ amount d (fun _ => 3) ≤ amount d (fun i => if i = 0 then 15 else 12) / 5 * 2 := by decide
  refine a (fun _ => 3) 2 (by decide) (fun _ => by decide) fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact (by decide : ∀ r ∈ rowsOf slant, side (fun _ => 3) 2 r ≤ 0) r hr
  · obtain ⟨⟨d, B⟩, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hd, H⟩ := h _ hp
    have h1 := H (fun i => if i = 0 then 0 else 3) 5 (by decide) (fun _ => by split <;> decide) (by decide)
    have h2 := H (fun i => if i = 0 then 15 else 12) 5 (by decide) (fun _ => by split <;> decide) (by decide)
    rw [Cleap.Bridge.M222Later.side_capRow _ (Cleap.Bridge.M222Later.sumsOf_fit d hd).within]
    have := all d hd
    dsimp only at h1 h2 ⊢
    omega

/-- **Nor do two levels of limits of the unknowns alone**: `(7/3, 2)` is left. So step M223's theorem doesn't reach it with two levels, and the command's limits have no room for three (`M223Rounds.no_third`). -/
theorem slant_unknowns (c₁ c₂ : List (Nat × Nat)) : ¬ Chain 2 (rowsOf slant) [c₁, c₂] := fun ⟨h₁, h₂, a⟩ => by
  have low : ∀ i, (0 : Int) ≤ if i = 0 then 7 else 6 := fun i => by split <;> decide
  have one : ∀ p ∈ c₁, side (fun i => if i = 0 then 7 else 6) 3 (Cleap.Bridge.M213Fact.cap 2 p.1 p.2) ≤ 0 := fun p hp => by
    obtain ⟨hj, H⟩ := h₁ p hp
    have := H (fun i => if i = 0 then 15 else 12) 5 (by decide) (fun _ => by split <;> decide) (by decide)
    rw [Cleap.Bridge.M213Second.side_cap hj]
    split at this <;> split <;> omega
  have rows₁ : ∀ r ∈ rowsOf slant ++ capRows 2 c₁, side (fun i => if i = 0 then 7 else 6) 3 r ≤ 0 := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact (by decide : ∀ r ∈ rowsOf slant, side (fun i => if i = 0 then 7 else 6) 3 r ≤ 0) r hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact one p hp
  -- The next limits are 2 at least, and `(2, 9/5)` has them.
  refine a (fun i => if i = 0 then 10 else 9) 5 (by decide) (fun _ => by split <;> decide) fun r hr => ?_
  have high : ∀ {c : List (Nat × Nat)}, (∀ p ∈ c, p.1 < 2 ∧ 2 ≤ p.2) → ∀ r ∈ capRows 2 c, side (fun i => if i = 0 then 10 else 9) 5 r ≤ 0 := fun h r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hj, h⟩ := h p hp
    rw [Cleap.Bridge.M213Second.side_cap hj]
    split <;> omega
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact (by decide : ∀ r ∈ rowsOf slant, side (fun i => if i = 0 then 10 else 9) 5 r ≤ 0) r hr
    · refine high (fun p hp => ⟨(h₁ p hp).1, ?_⟩) r hr
      have := (h₁ p hp).2 (fun i => if i = 0 then 7 else 6) 3 (by decide) low (by decide)
      split at this <;> omega
  · refine high (fun p hp => ⟨(h₂ p hp).1, ?_⟩) r hr
    have := (h₂ p hp).2 (fun i => if i = 0 then 7 else 6) 3 (by decide) low rows₁
    split at this <;> omega

/-- **The search needs the later round too**: with two rounds it stops, and with three it says no. -/
theorem later_round : once 2 slant { commandLimits with rounds := 2 } = .stopped ∧ once 2 slant { commandLimits with rounds := 3 } = .no := by decide +kernel

/-- So does its second half alone. -/
theorem later_second : (second 2 slant { commandLimits with rounds := 2 }).1 = false ∧ (second 2 slant { commandLimits with rounds := 3 }).1 = true := by decide +kernel

/-! ## Dropped facts -/

/-- **The guard `x ≤ 3` is dropped** in the second round, for `x ≤ 1`, which implies it. The evidence is for the guards as written all the same (`slant_no`). -/
theorem guard_gone : ([1, 0], -3) ∈ (second 2 slant { commandLimits with rounds := 1 }).2 ∧ ([1, 0], -3) ∉ (second 2 slant { commandLimits with rounds := 2 }).2 ∧
    ([1, 0], -1) ∈ (second 2 slant { commandLimits with rounds := 2 }).2 := by decide +kernel

/-- **Places**: with three every new fact is left out. Where facts are pushed out to make room, nine aren't enough, and without dropping eleven aren't. -/
theorem places : once 2 slant { commandLimits with facts := 3 } = .stopped ∧ once 2 slant { commandLimits with facts := 4 } = .no ∧
    once 2 slant { commandLimits with facts := 9, evict := true } = .stopped ∧ once 2 slant { commandLimits with facts := 10, evict := true } = .no ∧
    once 2 slant { commandLimits with facts := 11, dominance := false } = .stopped ∧ once 2 slant { commandLimits with facts := 12, dominance := false } = .no := by decide +kernel

/-- **Steps**: with 19 in all the search stops, and with 20 it has the answer. -/
theorem too_few : once 2 slant { commandLimits with pivots := 19 } = .stopped ∧ once 2 slant { commandLimits with pivots := 20 } = .no := by decide +kernel

/-! ## The neighbour -/

/-- `3x + 3 = 5y`, `x ≤ 4`. -/
def wider : List Con := [⟨1, [3, -5], 3⟩, ⟨2, [-3, 5], -3⟩, ⟨3, [1, 0], -4⟩]

/-- **One more for `x`, and there is a solution**, which the search finds. There is room, so that only the levels can fail. -/
theorem wider_yes : Twice 2 wider commandLimits 5 [] [] 1 ∧ Sol wider [4, 3] ∧ reply 2 wider = .yes [4, 3] := ⟨by decide, by unfold Sol; decide, by decide +kernel⟩

/-- **No levels of limits contradict it**, however many. -/
theorem wider_free (levels : List (List (Direction × Int))) : ¬ Levels 2 (rowsOf wider) levels := fun c => by
  have := c.none (gs := wider) (by decide) [4, 3]
  exact absurd this (by decide)

/-! ## The request of step M222 -/

/-- `x = y`, `x + y = 2z + 1`. -/
def odd : List Con := [⟨1, [1, -1, 0], 0⟩, ⟨2, [-1, 1, 0], 0⟩, ⟨3, [1, 1, -2], -1⟩, ⟨4, [-1, -1, 2], 1⟩]

def halves : List (Direction × Int) := [([(1, 0), (-1, 2)], 0), ([(-1, 0), (1, 2)], -1)]

def spared : List Direction := [[(1, 0)], [(1, 1)], [(1, 2)], [(1, 0), (1, 1)], [(1, 0), (1, 2)], [(1, 1), (1, 2)], [(1, 0), (-1, 1)], [(-1, 0), (1, 1)], [(-1, 0), (-1, 1)]]

theorem odd_spared : ∀ d ∈ spared, Spared 3 (rowsOf odd) d := fun d hd => by
  have all : ∀ d ∈ spared, (sparedBy 3 (rowsOf odd) d [1, 1, 1] 0 || sparedBy 3 (rowsOf odd) d [1, 1, 0] 2) = true := by decide
  exact (Bool.or_eq_true_iff.mp (all d hd)).elim sparedBy_ok sparedBy_ok

/-- **One level is enough there, and the theorem has that case too**, with 1,520 steps. Step M222 asked for 1,776: it counted a new fact for each divisor, and here both divisions are known to give nothing new. -/
theorem odd_steps : stepsOf 3 (top odd) (rowsOf odd) halves spared 0 = 1520 ∧ cutsOf 3 (rowsOf odd) halves = 0 ∧ handed 3 odd commandLimits = 1996 := by decide +kernel

theorem odd_no : ∃ D, (Cleap.Bridge.M182Retry.look 3 odd commandLimits ()).1 = .no D ∧ check 3 odd D = none := by
  have e : odd.map tight = odd := by decide
  exact Twice.accepted (b := 3) (caps := halves) (spared := spared) (levels := []) (by rw [e]; decide) (by rw [e]; exact Levels.of_check (pivots := 511) _ (by decide) (by decide +kernel))
    (by rw [e]; exact odd_spared) (by rw [e]; obtain ⟨h1, -, h2⟩ := odd_steps; show stepsOf _ _ _ _ _ 0 ≤ _; rw [h1, h2]; decide)

/-- **For three unknowns the next round is beyond the command's steps**: 20,521 for this request. The other limits have the room. -/
theorem odd_twice : stepsOf 3 (top odd) (rowsOf odd) halves spared 1 = 20521 ∧ Twice 3 odd commandLimits 3 halves spared 1 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M231Rounds.Twice.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M231Rounds.Twice.accepted

/-- info: 'Cleap.Bridge.M231Rounds.Levels.of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M231Rounds.Levels.of_check

/-- info: 'Cleap.Tests.M231Tests.slant_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slant_no

/-- info: 'Cleap.Tests.M231Tests.slant_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slant_once

/-- info: 'Cleap.Tests.M231Tests.slant_unknowns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms slant_unknowns

end Cleap.Tests.M231Tests
