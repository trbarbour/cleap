import Cleap.Bridge.M63Tests
import Cleap.Bridge.M85Work

/-!
# Cleap.Bridge.M85Tests: the bill of each kind of exit (step M85)

doc/TASK-LEAN-AFTER-811.md M85; doc/reports/REPORT-M85.md. The kernel runs the twin here. `scripts/m85` compares it with the compiled finders.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M63Joined (Limits)
open Cleap.Bridge.M63Tests (Shown shown swap)
open Cleap.Bridge.M85Work

namespace Cleap.Bridge.M85Tests

/-- The reply, the reported rounds, simplex steps and divisors, and the bill. -/
def ask (lim : Limits) (n : Nat) (s : Guards) : Shown × (Nat × Nat × Nat) × Bill :=
  let r := seek lim .nil (query n s)
  (shown r.1.1, (r.1.2.1.rounds, r.1.2.1.pivots, r.1.2.1.divisors), r.2)

/-! ## Answers of the first part -/

/-- **An exclusion**: no round is over, and there was a table for one all the same. The replay isn't reported. -/
theorem first_exclusion :
    ask {} 1 [([1], 1)] = (.excluded 1, (0, 0, 0), ⟨{ tables := 1, replays := 1, lines := 1 }, none⟩) := by decide +kernel

/-- **A point**: `3 ≤ 2a`. The first corner isn't whole, and the first divisor gives the bound that leads to the point. -/
theorem first_point :
    ask {} 1 [([-2], 3)] = (.point [2], (1, 3, 1),
      ⟨{ tables := 2, pivots := 3, cells := 2, points := 1, offers := 1, divisors := 1 }, none⟩) := by decide +kernel

/-! ## Two parts -/

/-- **An exclusion by the second part**: 22 reported steps are 9 and 13. Each part ended in a round, so there are 2 + 2 tables for 2 reported rounds. The evidence has five
lines, and the replay works out five. -/
theorem second_exclusion :
    ask {} 2 nested = (.excluded 5, (2, 22, 31),
      ⟨{ tables := 2, pivots := 9, cells := 106, offers := 26, divisors := 22 },
        some { tables := 2, pivots := 13, cells := 126, offers := 17, divisors := 9, replays := 1, lines := 5 }⟩) := by decide +kernel

/-- **A displaced fact, and a point by the second part.** `M63Tests.displaced` is the third divisor of this part. A fact that leaves takes nothing off the bill. -/
theorem displaced_point :
    ask { facts := 5 } 3 swap = (.point [0, 0, 1], (2, 14, 12),
      ⟨{ tables := 2, pivots := 4, cells := 42, offers := 1, divisors := 1 },
        some { tables := 2, pivots := 10, cells := 114, points := 1, offers := 20, divisors := 11 }⟩) := by decide +kernel

/-- **A stop at the allowance for divisors**: all 17 are made and reported. -/
theorem divisor_stop :
    ask { facts := 4, divisors := 17 } 2 nested = (.short .exhausted (some .facts), (2, 30, 17),
      ⟨{ tables := 2, pivots := 9, cells := 46, offers := 4 },
        some { tables := 2, pivots := 21, cells := 132, offers := 33, divisors := 17 }⟩) := by decide +kernel

/-- **A stop at the limit of rounds** is the one exit without a further table: 2 reported, 2 made. -/
theorem round_stop : (ask { facts := 5, rounds := 1 } 2 nested).1 = .stopped .rounds ∧ (ask { facts := 5, rounds := 1 } 2 nested).2.1.1 = 2 ∧
    (ask { facts := 5, rounds := 1 } 2 nested).2.2.total.tables = 2 := by decide +kernel

/-- **A step isn't a unit of work.** The first part makes 4 steps for both requests, with 36 entries for one and 72 for the other. -/
theorem steps_differ :
    let first (s : Guards) := let c := (ask {} 3 s).2.2.first; (c.pivots, c.cells)
    first M30Tests.solvable = (4, 36) ∧ first M34Tests.drifting = (4, 72) := by decide +kernel

/-! ## The negative control -/

/-- The simplex steps of steps M75 and M51 on `nested`, as the twins of step M75 run them. -/
def made (twice : Bool) : Nat :=
  let s := system (numIx .nil) 0 (query 2 nested)
  let x := if twice then M75Once.original ({} : M51Retire.Limits) s.1 s.2 (stage s.1 s.2 {}) else M75Once.once ({} : M51Retire.Limits) s.1 s.2 (stage s.1 s.2 {})
  Cost.pivots x.2 + ((ask {} 2 nested).2.2.second.getD {}).pivots

/-- **Equal values, equal reports, and different work**: step M51 also reports 22, and makes 31. -/
theorem duplicated :
    (M51Retire.seek { evict := false } .nil (query 2 nested)).2.1.pivots = 22 ∧ made false = 22 ∧ made true = 31 := by decide +kernel

/-! ## Clients -/

theorem nested_excl : Cleap.Bridge.AbsRules.Excl .nil (query 2 nested) := seek_excl (lim := {}) (by decide +kernel)

/-- For any request: what the finder reports as steps and divisors is what it made. -/
theorem honest (lim : Limits) (n : Nat) (s : Guards) :
    (seek lim .nil (query n s)).2.total.pivots = (M63Joined.seek lim .nil (query n s)).2.1.pivots ∧
    (seek lim .nil (query n s)).2.total.divisors = (M63Joined.seek lim .nil (query n s)).2.1.divisors := ⟨find_bill.1, find_bill.2.1⟩

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M85Work.find_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.find_value
/--
info: 'Cleap.Bridge.M85Work.find_bill' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.find_bill
/--
info: 'Cleap.Bridge.M85Work.opening_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.opening_cost
/--
info: 'Cleap.Bridge.M85Work.rounds_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.rounds_cost
/--
info: 'Cleap.Bridge.M85Work.first_lines' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.first_lines
/--
info: 'Cleap.Bridge.M85Work.later_lines' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.later_lines
/--
info: 'Cleap.Bridge.M85Work.duplicate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.duplicate
/--
info: 'Cleap.Bridge.M85Work.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M85Work.seek_excl

end Cleap.Bridge.M85Tests
