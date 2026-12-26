import Cleap.Bridge.M34Tests
import Cleap.Bridge.M57Tests
import Cleap.Bridge.M76Loop

/-!
# Cleap.Bridge.M76Tests: a limit on the numbers of a whole run (step M76)

doc/TASK-LEAN-AFTER-754.md M76; doc/reports/REPORT-M76.md. The kernel runs the checked finder here. `scripts/m76` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src)
open Cleap.Bridge.M30Bound (Tab Eqn Reply Work Limits Corner start)
open Cleap.Bridge.M34Tests (nested stalled)
open Cleap.Bridge.M57Bits (Gauge Op len longest)
open Cleap.Bridge.M57Tests (big equal equalRow ring rows)
open Cleap.Bridge.M76Loop

namespace Cleap.Bridge.M76Tests

def halt? {σ α : Type} : Run σ α → Option Halt
  | .error (h, _) => some h
  | .ok _ => none

/-- Step M57's halt. -/
def old? {σ α : Type} : M57Bits.Run σ α → Option M57Bits.Halt
  | .error (h, _) => some h
  | .ok _ => none

/-! ## A starting table over the limit, and no pivot -/

/-- `a ≤ 2 ^ 100`, which `0` satisfies, and `a + 2 ^ 100 ≤ 0`, which nothing does. -/
def far : Guards := [([1], -(2 ^ 100))]
def beyond : Guards := [([1], 2 ^ 100)]

/-- **Refused with no pivot at all**, also if none is allowed. Step M57 lets both tables through, since it does nothing with them. -/
theorem refused :
    halt? ((Meter.plain 64).solve 0 (start 1 [(.row 0, ([1], -(2 ^ 100)))]) ()) = some (.start 101) ∧
    halt? ((Meter.plain 64).solve 0 (start 1 [(.row 0, ([1], 2 ^ 100))]) ()) = some (.start 101) ∧
    old? ((Gauge.plain 64).settle 0 (start 1 [(.row 0, ([1], -(2 ^ 100)))]) ()) = none ∧
    old? ((Gauge.plain 64).settle 0 (start 1 [(.row 0, ([1], 2 ^ 100))]) ()) = none := by decide +kernel

/-- **What that costs**: step M57 answers both requests with the limit 64, and here both halt. With 101 digits both are answered, with 100 none. -/
theorem price :
    M57Bits.Run.solves (M57Bits.seek 64 {} .nil (query 1 far)) = true ∧ M57Bits.Run.excludes (M57Bits.seek 64 {} .nil (query 1 beyond)) = true ∧
    halt? (seek 64 {} .nil (query 1 far)) = some (.start 101) ∧ halt? (seek 64 {} .nil (query 1 beyond)) = some (.start 101) ∧
    halt? (seek 100 {} .nil (query 1 far)) = some (.start 101) ∧ halt? (seek 100 {} .nil (query 1 beyond)) = some (.start 101) ∧
    solves (seek 101 {} .nil (query 1 far)) = true ∧ excludes (seek 101 {} .nil (query 1 beyond)) = true := by decide +kernel

/-- **A halt proves nothing.** The same one, for a request with a result and for one without. -/
theorem halt_says_nothing :
    halt? (seek 64 {} .nil (query 1 far)) = halt? (seek 64 {} .nil (query 1 beyond)) ∧
    (∃ v, Total v ∧ Derives .nil (query 1 far) v) ∧ Excl .nil (query 1 beyond) :=
  ⟨by decide +kernel, seek_result (digits := 101) (lim := {}) (by decide +kernel) price.2.2.2.2.2.2.1, seek_excl price.2.2.2.2.2.2.2⟩

/-! ## A cancellation -/

/-- Two equal guards `2 ^ 40 (a + b) ≥ 2 ^ 40` as a table. -/
def same : Tab := start 2 [(.row 0, ([-big, -big], big)), (.row 1, ([-big, -big], big))]

/-- The end of a run of one round's first phase: how it ended, the steps that are left, and the digits of the table there. -/
def ended {σ : Type} : Run σ (Corner × Nat) → Option (String × Nat × Nat)
  | .ok ((.reached t, k), _) => some ("reached", k, M57Bits.Tab.size t)
  | .ok ((.clash t _, k), _) => some ("clash", k, M57Bits.Tab.size t)
  | .ok ((.spent, k), _) => some ("spent", k, 0)
  | .error _ => none

/-- **The products are counted, and not what is left of them.** The first pivot makes numbers of 81 digits, whose differences are all 0. The tables before and
after it have 41. With the limit 83 the run goes on to the corner, with 82 it stops before the pivot. A look at the tables alone would let 41 pass. -/
theorem cancellation :
    ended ((Meter.plain 83).solve 5 same ()) = some ("reached", 4, 41) ∧
    halt? ((Meter.plain 82).solve 5 same ()) = some (.step (.long 83)) ∧ halt? ((Meter.plain 41).solve 5 same ()) = some (.step (.long 83)) ∧
    halt? ((Meter.plain 40).solve 5 same ()) = some (.start 41) := by decide +kernel

/-- **The number of pivots is a limit of its own**: with none the run stops as step M30's does, and only if the table is allowed. -/
theorem pivots_too :
    ended ((Meter.plain 83).solve 0 same ()) = some ("spent", 0, 0) ∧ halt? ((Meter.plain 40).solve 0 same ()) = some (.start 41) := by decide +kernel

/-! ## Whole runs -/

/-- How many rounds started, how many operations were done, and the longest number that is covered. -/
def seen (digits : Nat) (n : Nat) (s : Guards) : Option Halt × Nat × Nat × Nat :=
  let r := find (Meter.all digits) [] {} n (rows s)
  let es := notes r
  (halt? r, (es.filter fun | .start _ => true | .op _ => false).length, (es.filter fun | .start _ => false | .op _ => true).length,
    longest (es.flatMap Event.numbers))

/-- **At the limit and one digit below it.** `nested` needs two rounds, so its second table is a restart. Its 13 operations make numbers of 10 digits, and the
largest bound is 12. `ring` ends in one round, with 16 digits and the bound 18. With one digit less both halt on the way, and what was done until then is covered. -/
theorem cutoff :
    seen 12 2 nested = (none, 2, 13, 10) ∧ seen 11 2 nested = (some (.step (.long 12)), 1, 3, 8) ∧
    seen 18 4 ring = (none, 1, 3, 16) ∧ seen 17 4 ring = (some (.step (.long 18)), 1, 2, 11) := by decide +kernel

/-- **A table over the limit is refused at a restart as well.** Here the facts of the round are given. In no run of the measurement did this happen: there an
operation of the round before was always at the limit first. -/
theorem restart_refused :
    halt? ((Meter.plain 8).rounds 2 (rows nested) 60 8 2000 ⟨[], [(.row 0, ([2, -2], -5)), (.line 0, ([1, 0], -1000))], false⟩ ()) = some (.start 10) := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M76Loop.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.find_same
/--
info: 'Cleap.Bridge.M76Loop.find_m57' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.find_m57
/--
info: 'Cleap.Bridge.M76Loop.find_more' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.find_more
/--
info: 'Cleap.Bridge.M76Loop.find_covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.find_covered
/--
info: 'Cleap.Bridge.M76Loop.solve_refused' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M76Loop.solve_refused
/--
info: 'Cleap.Bridge.M76Loop.corner_fits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.corner_fits
/--
info: 'Cleap.Bridge.M76Loop.parts_fits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.parts_fits
/--
info: 'Cleap.Bridge.M76Loop.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.seek_excl
/--
info: 'Cleap.Bridge.M76Loop.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.seekValue_excl
/--
info: 'Cleap.Bridge.M76Loop.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M76Loop.seek_result

end Cleap.Bridge.M76Tests
