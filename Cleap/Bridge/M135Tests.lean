import Cleap.Bridge.M33First
import Cleap.Bridge.M34Tests
import Cleap.Bridge.M106Tests
import Cleap.Bridge.M113Look
import Cleap.Bridge.M135Miss

/-!
# Cleap.Bridge.M135Tests: a request for each limit, and misses with a second search beside them (step M135)

doc/TASK-LEAN-AFTER-1033.md M135; doc/reports/REPORT-M135.md. Lean's kernel runs both searches itself here. `scripts/m135` has the measurement.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint (system)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M106Tests (family)
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M135Miss

namespace Cleap.Bridge.M135Tests

/-- The limits of step LU2. -/
def usual : M92Joint.Limits := { caps := { table := 1024 } }

/-- Whether the finder has an answer, and what was in the way. -/
def ask (lim : M92Joint.Limits) (n : Nat) (s : Guards) : Bool × List Barrier :=
  let c := system (SumFibre.numIx .nil) 0 (query n s)
  let r := counted c.1 c.2 lim
  (r.found.answers, r.barriers)

/-- The table of step M39's tests. `some false` is "no". -/
def today (n : Nat) (s : Guards) : Option Bool :=
  (M33First.table (Γ := []) libXVChecker ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩ Cleap.Source.Env.nil (query n s) .any).answer

/-! ## Each limit by itself -/

/-- The first divisor of the first guard, left out because no new fact had room. -/
def skipped : Barrier := .divisor ⟨.skipped, ⟨.row 0, 2⟩⟩

/-- **One request, seven limits.** `2a + 1 ≤ 2b + 6`, … (step M34's `nested`) has an answer with the usual limits. Each limit alone can prevent it, and is then named. One more is enough again. -/
theorem each_limit :
    ask usual 2 nested = (true, []) ∧
    ask { usual with rounds := 1 } 2 nested = (false, [.rounds, .rounds]) ∧ ask { usual with rounds := 2 } 2 nested = (true, []) ∧
    ask { usual with pivots := 21 } 2 nested = (false, [.steps]) ∧ ask { usual with pivots := 22 } 2 nested = (true, []) ∧
    ask { usual with facts := 4 } 2 nested = (false, [skipped, .facts, .facts]) ∧ ask { usual with facts := 5 } 2 nested = (true, []) ∧
    ask { usual with archive := 7 } 2 nested = (false, [.archive]) ∧ ask { usual with archive := 8 } 2 nested = (true, []) := by decide +kernel

theorem each_length :
    ask { usual with caps := { usual.caps with table := 11 } } 2 nested = (false, [.table (.step (.long 12)), .table (.step (.long 12))]) ∧
    ask { usual with caps := { usual.caps with table := 12 } } 2 nested = (true, []) ∧
    ask { usual with caps := { usual.caps with rounds := 3 } } 2 nested = (false, [.sum ⟨.bound 0, 7⟩, .sum ⟨.bound 0, 7⟩]) ∧
    ask { usual with caps := { usual.caps with rounds := 4 } } 2 nested = (true, []) ∧
    ask { usual with caps := { usual.caps with final := 3 } } 2 nested = (false, [.final 4]) ∧
    ask { usual with caps := { usual.caps with final := 4 } } 2 nested = (true, []) := by decide +kernel

/-- **The divisors.** `1 ≤ 5 (t - a - b) ≤ 4` needs the divisor 5, the fourth one. -/
theorem divisor_needed :
    ask { usual with divisors := 3 } 3 (family 5 1) = (false, [.divisor ⟨.exhausted, ⟨.row 0, 5⟩⟩, .divisor ⟨.exhausted, ⟨.row 0, 2⟩⟩, .rounds]) ∧
    ask { usual with divisors := 4 } 3 (family 5 1) = (true, []) := by decide +kernel

/-! ## Beside today's search -/

/-- `2c·a = 2c·b + c`, step M39's family. -/
def twos (c : Nat) : Guards := [([2 * c, -(2 * c)], c), ([-(2 * c), 2 * c], -c)]

/-- **A miss with the usual limits, which today's search answers at once.** The contradiction was there, and its last sum needs one bit more than the 256. -/
theorem displaced : (ask usual 2 (twos (10 ^ 76))).1 = true ∧ (ask usual 2 (twos (10 ^ 77))).1 = false ∧ (ask usual 2 (twos (10 ^ 77))).2.getLast? = some (.final 257) ∧
    today 2 (twos (10 ^ 77)) = some false := by decide +kernel

/-- The numbers can also be too long for the first table. -/
theorem displaced_start : ask usual 2 (twos (10 ^ 309)) = (false, [.table (.start 1028), .table (.start 1028)]) ∧ today 2 (twos (10 ^ 309)) = some false := by decide +kernel

/-- **Neither search answers**, and both come to an end. -/
theorem neither : (ask { usual with divisors := 3 } 3 (family 5 1)).1 = false ∧ today 3 (family 5 1) = none := by decide +kernel

/-- **A miss that no limit caused**: `13a = 2b + 17c + 21`. It has solutions, such as `(3, 9, 0)`, but nothing new follows. No limit is named. -/
theorem closes : ask usual 3 [([-13, 2, 17], 21), ([13, -2, -17], -21)] = (false, []) := by decide +kernel

/-! ## The work -/

/-- **A miss can make more steps than the limit allows**: four in place of three, after a refused table in the first half. So `spent_steps` needs a factor above 1. -/
theorem over : let lim : M92Joint.Limits := { pivots := 3, facts := 6, caps := { table := 7 } }
    let c := system (SumFibre.numIx .nil) 0 (query 3 (family 5 1))
    (counted c.1 c.2 lim).found.answers = false ∧ (spent lim (counted c.1 c.2 lim)).steps = 4 := by decide +kernel

/-- **The round in which a half ends counts.** Both halves are allowed one round here and begin it. With the usual limits each half begins two. -/
theorem rounds_counted : let c := system (SumFibre.numIx .nil) 0 (query 2 nested)
    let one : M92Joint.Limits := { usual with rounds := 1 }
    (spent one (counted c.1 c.2 one)).rounds = 2 ∧ (spent usual (counted c.1 c.2 usual)).rounds = 4 := by decide +kernel

/-- `c = 99,999`. The first finder of step M30 tried every divisor of `2c`. -/
theorem hundred_thousand : Excl .nil (query 2 (twos 99999)) := M113Look.seek_excl (lim := usual) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M135Miss.unnamed_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M135Miss.unnamed_closed
/--
info: 'Cleap.Bridge.M135Miss.spent_steps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M135Miss.spent_steps
/--
info: 'Cleap.Bridge.M135Miss.spent_whole' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M135Miss.spent_whole
/--
info: 'Cleap.Bridge.M135Miss.spent_divisors' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M135Miss.spent_divisors
/--
info: 'Cleap.Bridge.M135Miss.spent_rounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M135Miss.spent_rounds
/--
info: 'Cleap.Bridge.M135Tests.each_limit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms each_limit
/--
info: 'Cleap.Bridge.M135Tests.displaced' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms displaced
/--
info: 'Cleap.Bridge.M135Tests.hundred_thousand' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms hundred_thousand

end Cleap.Bridge.M135Tests
