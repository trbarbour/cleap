import Cleap.Bridge.M25Box
import Cleap.Bridge.M25Client
import Cleap.Bridge.M15Tests

/-!
# Cleap.Bridge.M25Tests: boxes that exclude, and boxes that must not (step M25)

doc/TASK-LEAN-PARALLEL-501.md M25. The requests are drawn and the multipliers found outside the library, by `scripts/m25`
(`doc/reports/REPORT-M25.md`); the ones that the brief names are repeated here, with their evidence.
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M15Sum (valueSumOk)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M25Client
open Cleap.Source (Total Derives)

namespace Cleap.Bridge.M25Tests

/-! ## The ten named requests -/

/-- A generated request and its evidence: the unknowns, the guards, the value, a list of multipliers for each unknown, and a solution of the
rows in fractions, `point` over `over`. -/
structure Case where
  unknowns : Nat
  guards : List (List Int × Int)
  value : Nat
  multipliers : List (List Int)
  over : Nat
  point : List Nat

def Case.rows (c : Case) : List Con := (valueSystem .nil (query c.unknowns c.guards) (.ofNat c.value)).2

def boxed : List Case := [
  -- A:645 at 3
  ⟨4, [([2, -3, 1, -2], 7), ([-1, 2, 1, 0], -1), ([-2, -2, -3, 2], 3)], 3,
    [[0, 0, 0, 1, 0], [0, 1, 0, 1, 0], [2, 5, 2, 5, 0], [4, 11, 5, 13, 0]], 2, [6, 4, 0, 7]⟩,
  -- A:1895 at 3
  ⟨4, [([1, -1, 1, 2], -4), ([-2, 2, 0, -2], 7), ([-2, -2, -2, -3], -6)], 3,
    [[0, 0, 0, 1, 0], [1, 1, 0, 1, 0], [1, 1, 0, 1, 0], [2, 1, 0, 0, 0]], 2, [6, 0, 0, 1]⟩,
  -- A:8533 at 0
  ⟨3, [([-3, 2, 1], -2), ([-1, -1, -3], 2), ([-3, -1, -3], -5), ([-1, -2, 0], 1)], 0,
    [[0, 0, 0, 0, 1, 0], [3, 1, 0, 0, 10, 0], [1, 0, 0, 1, 4, 0]], 2, [0, 1, 1]⟩,
  -- A:9648 at 0
  ⟨4, [([-1, 2, 2, 2], -5), ([-2, -3, -1, -1], 7)], 0,
    [[0, 0, 1, 0], [1, 0, 1, 0], [3, 2, 7, 0], [3, 2, 7, 0]], 4, [0, 9, 1, 0]⟩,
  -- A:10830 at 0
  ⟨3, [([0, -1, -3], 2), ([1, -1, -1], -9), ([-2, -2, -2], 7), ([2, 2, 2], -7)], 0,
    [[0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 2], [0, 0, 0, 1, 0, 2]], 2, [0, 7, 0]⟩,
  -- A:13958 at 0
  ⟨4, [([-1, 0, 2, 1], -3), ([1, 2, -3, -2], 4), ([1, -3, -1, -2], -5), ([-1, 1, 2, -3], 4), ([-3, -3, -2, 1], 1)], 0,
    [[0, 0, 0, 0, 0, 1, 0], [7, 4, 0, 0, 1, 6, 0], [8, 0, 0, 3, 1, 14, 0], [13, 6, 0, 0, 4, 19, 0]], 8, [0, 5, 4, 15]⟩,
  -- A:17996 at 0
  ⟨4, [([0, 1, -1, -1], -6), ([-2, 0, 2, -1], -1), ([-1, -3, -1, 1], 7), ([-3, 0, 0, -3], 7), ([-1, 1, 0, 1], -5)], 0,
    [[0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 3, 6, 0], [0, 4, 1, 0, 3, 12, 0], [0, 1, 2, 0, 6, 10, 0]], 3, [0, 8, 4, 7]⟩,
  -- C:4679 at 3
  ⟨4, [([-2, -1, -1, -1], 114), ([0, 1, 0, 2], -53), ([2, 1, 2, -2], -116), ([-2, -1, 0, 0], -86)], 3,
    [[0, 0, 0, 0, 1, 0], [2, 2, 1, 0, 2, 0], [2, 3, 2, 0, 0, 0], [0, 1, 0, 0, 0, 0]], 2, [6, 0, 163, 53]⟩]

/-- **The check accepts all eight**, on the terms. The work is what the one with most work needs, `A:10830`. -/
theorem boxed_ok : boxed.all (fun c =>
    valueBoxOk true .nil (query c.unknowns c.guards) (.ofNat c.value) c.multipliers 18) = true := by decide +kernel

/-- **None of the eight values is a result.** -/
theorem boxed_excluded : ∀ c ∈ boxed, ¬ Derives .nil (query c.unknowns c.guards) (.ofNat c.value) := fun c hc =>
  valueBoxOk_excl (List.all_eq_true.mp boxed_ok c hc) (Total.ofNat c.value)

/-- The fractions satisfy the rows, all of them. -/
theorem boxed_fractions : boxed.all (fun c =>
    let s := valueSystem .nil (query c.unknowns c.guards) (.ofNat c.value)
    decide (0 < c.over) && (c.point.length == s.1) &&
      s.2.all fun r => decide (dot r.cs c.point + (c.over : Int) * r.k ≤ 0)) = true := by decide +kernel

/-- **So no sum of step M15 excludes any of them**, whatever its multipliers. -/
theorem boxed_no_sum : ∀ c ∈ boxed, ∀ ls,
    valueSumOk .nil (query c.unknowns c.guards) (.ofNat c.value) ls = false := fun c hc ls => by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp boxed_fractions c hc)
  have h1 := Bool.and_eq_true_iff.mp h.1
  unfold valueSumOk
  dsimp only
  rw [no_sum_of_fraction (d := c.over) (Int.natCast_pos.mpr (of_decide_eq_true h1.1))
    (fun r hr => of_decide_eq_true (List.all_eq_true.mp h.2 r hr)) (eq_of_beq h1.2) ls, Bool.and_false]

/-- The sides, how many candidates they leave, the work without cuts and the work with them. -/
def Case.costs (c : Case) : Option (List Nat × Nat × Nat × Nat) :=
  match sides c.unknowns c.rows c.multipliers with
  | .ok (.sides us) => some (us, volume us, full us, 20 - (scan true us (rowsOf c.rows) 20).2)
  | _ => none

/-- **Six of the eight need no search**: rounding the sides down leaves a box in which one row fails everywhere, and the first unit of work
finds that out. -/
theorem boxed_costs : boxed.map Case.costs =
    [some ([3, 2, 0, 3], 48, 77, 5), some ([3, 0, 0, 0], 4, 17, 1), some ([0, 0, 1], 2, 5, 1), some ([0, 2, 0, 0], 3, 11, 1),
      some ([0, 3, 3], 16, 22, 18), some ([0, 0, 0, 2], 3, 7, 1), some ([0, 2, 1, 2], 18, 29, 1),
      some ([3, 0, 81, 26], 8856, 9193, 1)] := by decide +kernel

/-! ### The two that are blocked -/

/-- `A:18624` at 0 and `A:15036` at 3. -/
def rows18624 : List Con := (valueSystem .nil (query 4 [([0, 0, -2, 2], -3), ([1, 2, 2, -3], 7), ([-2, -2, 1, -1], -8),
  ([0, -2, 2, -1], -1), ([1, 2, 2, -3], 4)]) (.ofNat 0)).2
def rows15036 : List Con := (valueSystem .nil (query 4 [([-1, 2, -3, 1], 7), ([-3, 1, 2, -3], 0), ([-2, -1, 2, -1], 0),
  ([-2, -2, 2, 0], 5)]) (.ofNat 3)).2

/-- **No multipliers and no amount of work exclude them in this way**: the unknown 1 grows for ever along `[0, 1, 2, 2]` and `[0, 1, 1, 1]`. -/
theorem blocked (cut : Bool) (lss : List (List Int)) (work : Nat) :
    (∃ why, judge cut 4 rows18624 lss work = .refused why) ∧ ∃ why, judge cut 4 rows15036 lss work = .refused why :=
  ⟨unbounded_blocks (z := [0, 0, 5, 8]) (r := [0, 1, 2, 2]) (d := 2) (i := 1) (by decide) rfl (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) lss work,
    unbounded_blocks (z := [18, 16, 19, 0]) (r := [0, 1, 1, 1]) (d := 6) (i := 1) (by decide) rfl (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) lss work⟩

theorem rows_blocked :
    rows18624 = [⟨1, [0, 0, -2, 2], -3⟩, ⟨2, [1, 2, 2, -3], 7⟩, ⟨3, [-2, -2, 1, -1], -8⟩, ⟨4, [0, -2, 2, -1], -1⟩, ⟨5, [1, 2, 2, -3], 4⟩,
      ⟨0, [1, 0, 0, 0], 0⟩, ⟨0, [-1, 0, 0, 0], 0⟩] ∧
    rows15036 = [⟨1, [-1, 2, -3, 1], 7⟩, ⟨2, [-3, 1, 2, -3], 0⟩, ⟨3, [-2, -1, 2, -1], 0⟩, ⟨4, [-2, -2, 2, 0], 5⟩,
      ⟨0, [1, 0, 0, 0], -3⟩, ⟨0, [-1, 0, 0, 0], 3⟩] := by decide +kernel

/-- **Being blocked doesn't mean that there is a solution**: neither has one, by linear arithmetic with whole numbers. That is a proof for these
two and no certificate that this check, or a table, could read. -/
theorem blocked_unsolved : ∀ y : List Nat, y.length = 4 → ¬ Sol rows18624 y ∧ ¬ Sol rows15036 y := by
  intro y hl
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = [a, b, c, d] := by
    match y, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [rows_blocked.1, rows_blocked.2]
  constructor <;> intro h <;>
    simp only [Sol, List.forall_mem_cons, Con.holds, dot, decide_eq_true_eq] at h <;> omega

/-! ## Controls of the box -/

/-- `x ≤ 3` and `3 ≤ x`. -/
def three : List Con := [⟨1, [1], -3⟩, ⟨2, [-1], 3⟩]

/-- **A solution just outside a claimed box**: up to 2 the search clears everything, and 3 is a solution. The check never searches that box: its
side comes from the multipliers, and no multipliers give a side below 3. -/
theorem outside : (scan true [2] (rowsOf three) 10).1 = .cleared ∧ Sol three [3] ∧
    judge true 1 three [[1, 0]] 10 = .found [3] [3] ∧ ∀ ls u, edge 1 three 0 ls = .ok (.upTo u) → 3 ≤ u :=
  ⟨by decide +kernel, by unfold Sol; decide, by decide +kernel, fun _ _ h => edge_upTo (y := [3]) h (by unfold Sol; decide)⟩

/-- `x ≤ 2`, `y ≤ 2` and `4 ≤ x + y`: only the last corner. -/
def corner : List Con := [⟨1, [1, 0], -2⟩, ⟨2, [0, 1], -2⟩, ⟨3, [-1, -1], 4⟩]

/-- **On the last face, and stopped in the last branch.** Seven units find the corner. Six have cleared all but the last number, and the verdict
is `spent`, not `cleared`. So it is without cuts, at 13 and 12. -/
theorem last_branch :
    judge true 2 corner [[1, 0, 0], [0, 1, 0]] 7 = .found [2, 2] [2, 2] ∧
    judge true 2 corner [[1, 0, 0], [0, 1, 0]] 6 = .spent [2, 2] ∧
    judge false 2 corner [[1, 0, 0], [0, 1, 0]] 13 = .found [2, 2] [2, 2] ∧
    judge false 2 corner [[1, 0, 0], [0, 1, 0]] 12 = .spent [2, 2] := by decide +kernel

/-- The same with nothing there, `x + y = 7/2` in `A:10830`: one unit too few is no exclusion. -/
theorem interrupted :
    (boxed[4]?.map fun c => [18, 17].map fun w => judge true c.unknowns c.rows c.multipliers w) =
      some [.cleared [0, 3, 3], .spent [0, 3, 3]] ∧
    (boxed[4]?.map fun c => [22, 21].map fun w => judge false c.unknowns c.rows c.multipliers w) =
      some [.cleared [0, 3, 3], .spent [0, 3, 3]] := by decide +kernel

/-- **A generated system whose only point is the last corner**: `A:11989` at 3, which step M17 left open. -/
theorem corner_found :
    judge true 4 (valueSystem .nil (query 4 [([0, -1, 0, 1], -1), ([2, -2, -2, -2], -1), ([1, 0, -3, 2], -4), ([-3, 2, 2, -1], 7)])
      (.ofNat 3)).2 [[0, 0, 0, 0, 1, 0], [0, 1, 6, 10, 22, 0], [6, 1, 0, 4, 10, 0], [6, 0, 2, 3, 7, 0]] 20 =
      .found [3, 1, 1, 2] [3, 1, 1, 2] := by decide +kernel

/-- **No unknowns**: the box has one point, the empty list, and looking at it is one unit of work. -/
theorem no_unknowns :
    judge true 0 [] [] 1 = .found [] [] ∧ judge true 0 [⟨1, [], 0⟩] [] 1 = .found [] [] ∧
    judge true 0 [⟨1, [], 1⟩] [] 1 = .cleared [] ∧ judge true 0 [⟨1, [], 1⟩] [] 0 = .spent [] ∧
    judge true 0 [⟨1, [], 1⟩] [[1]] 1 = .refused (.count 0 1) := by decide +kernel

/-- **A bound below zero**, `x ≤ -1`, is an exclusion without a search. At `x ≤ 0` the side is 0. -/
theorem below_zero :
    judge true 1 [⟨1, [1], 1⟩] [[1]] 0 = .empty ∧ edge 1 [⟨1, [1], 0⟩] 0 [1] = .ok (.upTo 0) := ⟨by decide +kernel, rfl⟩

/-- `x ≤ y` and `x ≤ 5`: `y` has no bound. -/
def loose : List Con := [⟨1, [1, -1], 0⟩, ⟨2, [1, 0], -5⟩]

/-- **What gives no side, with the reason**: a coefficient of another unknown below zero, an unknown that isn't in the sum, a negative
multiplier, too few of them, and one list where two are needed. -/
theorem refusals :
    [[1, 0], [0, 1], [-1, 1], [1]].map (edge 2 loose 1) =
      [.error (.leftover 1 (-1)), .error .unbounded, .error .malformed, .error .malformed] ∧
    judge true 2 loose [[0, 1], [0, 1]] 100 = .refused (.side 1 .unbounded) ∧
    judge true 2 loose [[0, 1]] 100 = .refused (.count 2 1) := ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- **What the refusal of a leftover is for**: read without it, the first row would say `x ≤ 0`, and `x = y = 5` satisfies both. -/
theorem leftover_unsound : edge 2 loose 0 [1, 0] = .error (.leftover 1 (-1)) ∧ Sol loose [5, 5] :=
  ⟨rfl, by unfold Sol; decide⟩

/-- **A side is rounded down**: `2x ≤ 7` leaves 3, and 3 is a solution. -/
theorem rounded_side : edge 1 [⟨1, [2], -7⟩] 0 [1] = .ok (.upTo 3) ∧ Sol [⟨1, [2], -7⟩] [3] :=
  ⟨rfl, by unfold Sol; decide⟩

/-! ## Candidates and solutions in fractions -/

/-- The rows of `A:10830` at 0. -/
def tens : List Con := [⟨1, [0, -1, -3], 2⟩, ⟨2, [1, -1, -1], -9⟩, ⟨3, [-2, -2, -2], 7⟩, ⟨4, [2, 2, 2], -7⟩, ⟨0, [1, 0, 0], 0⟩,
  ⟨0, [-1, 0, 0], 0⟩]

/-- **Sixteen candidates, and as many solutions in fractions as one likes**: `t / 2m` and `7/2 - t / 2m` for every `t` up to `7m`. The volume counts
the whole numbers in the box and nothing else. -/
theorem halves_many : (boxed[4]?.map Case.rows) = some tens ∧ volume [0, 3, 3] = 16 ∧
    ∀ m t : Nat, t ≤ 7 * m → ∀ c ∈ tens, dot c.cs [0, t, 7 * m - t] + ((2 * m : Nat) : Int) * c.k ≤ 0 := by
  refine ⟨by decide +kernel, by decide, fun m t ht c hc => ?_⟩
  unfold tens at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot] <;> omega

/-! ## A query -/

/-- For `halves`: the sides of `a`, `b` and `c`. The rows are the two guards, then the result at most and at least the value. -/
def sidesH : List (List Int) := [[0, 0, 1, 0], [1, 0, 0, 1], [1, 0, 0, 1]]

/-- **With `p = 7` the query doesn't give 0.** -/
theorem halves_zero : ¬ Derives (Inp.env (halves.input 7)) halves.negQuery.body (.ofNat 0) :=
  BoxCert.excl ⟨sidesH, 18, by decide +kernel⟩ (Total.ofNat 0)

/-- **The same multipliers elsewhere**: at the value 1 and at `p = 6` the search finds numbers, so nothing is excluded. At 2 and at 4 they
exclude again, and at 8 the guards bound the sum below zero. -/
theorem halves_others :
    let go (p v : Nat) := let s := valueSystem (Inp.env (halves.input p)) halves.negQuery.body (.ofNat v)
      judge true s.1 s.2 sidesH 40
    [go 7 0, go 7 1, go 6 0, go 7 2, go 7 4, go 7 8] =
      [.cleared [0, 3, 3], .found [1, 3, 3] [1, 0, 3], .found [0, 3, 3] [0, 0, 3], .cleared [2, 2, 2], .cleared [4, 1, 1], .empty] := by
  decide +kernel

/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show halves.reply (Request.value (halves.input 7) (.ofNat 0)) run

/-- **A bound below zero is the sum of step M15**: `pinned` at 1, with that step's multipliers. -/
theorem pinned_empty :
    let s := valueSystem (Inp.env M13Client.pinned.input) M13Client.pinned.negQuery.body (.ofNat 1)
    judge true s.1 s.2 [M15Tests.twice, [], [], []] 0 = .empty ∧
    sumOk s.2 (List.replicate s.1 0) M15Tests.twice = true := by decide +kernel

/-- **Guards that nothing satisfies**, `2x + 2y = 7`: here the box excludes every value, since no equation of a value is among the rows. -/
theorem odd_absent : Cleap.Bridge.AbsRules.Excl .nil (query 2 [([2, 2], -7), ([-2, -2], 7)]) :=
  guards_excl (cut := true) (lss := [[1, 0], [1, 0]]) (work := 18) (by decide +kernel)

/-- **A value whose equation isn't read is refused**, whatever the evidence, as in step M15. -/
theorem unread : valueBoxOk true (Inp.env M15Client.pinnedSum.input) M15Client.pinnedSum.negQuery.body (.ofNat 1) [] 100 = false := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M25Box.judge_excludes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M25Box.judge_excludes
/--
info: 'Cleap.Bridge.M25Box.judge_decides' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M25Box.judge_decides
/--
info: 'Cleap.Bridge.M25Box.judge_found' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M25Box.judge_found
/--
info: 'Cleap.Bridge.M25Box.unbounded_blocks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M25Box.unbounded_blocks
/--
info: 'Cleap.Bridge.M25Box.valueBoxOk_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M25Box.valueBoxOk_excl
/--
info: 'Cleap.Bridge.M25Box.guards_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M25Box.guards_excl
/--
info: 'Cleap.Bridge.M25Tests.boxed_excluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxed_excluded
/--
info: 'Cleap.Bridge.M25Tests.blocked_unsolved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms blocked_unsolved

end Cleap.Bridge.M25Tests
