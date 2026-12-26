import Cleap.Bridge.M34Tests
import Cleap.Bridge.M63Joined

/-!
# Cleap.Bridge.M63Tests: one search with limits for divisors, active facts and evidence (step M63)

doc/TASK-LEAN-AFTER-692.md M63; doc/reports/REPORT-M63.md. The kernel runs the finder here. `scripts/m63` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Line Rule firstWrong)
open Cleap.Bridge.M30Bound (Stop)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M51Retire (State)
open Cleap.Bridge.M63Joined

namespace Cleap.Bridge.M63Tests

/-- What a test reads off a reply. -/
inductive Shown where
  | excluded (lines : Nat)
  | point (y : List Nat)
  /-- Every divisor was tried. -/
  | stopped (why : Stop)
  /-- As `stopped`, but at the limit of the archive. -/
  | archive
  /-- A divisor was left out. `none` is the limit of the archive again. -/
  | short (cause : Cause) (why : Option Stop)
  deriving DecidableEq, Repr

def shown {n : Nat} {gs : List Con} : Found n gs → Shown
  | .whole (.replied (.excluded D _)) => .excluded D.lines.length
  | .whole (.replied (.point y ..)) => .point y
  | .whole (.replied (.stopped w)) => .stopped w
  | .whole .archive => .archive
  | .short l w => .short l.cause w

def ask (lim : Limits) (n : Nat) (s : Guards) : Shown := shown (seek lim .nil (query n s)).1
def tried (lim : Limits) (n : Nat) (s : Guards) : Nat := (seek lim .nil (query n s)).2.1.divisors
def last? (lim : Limits) (n : Nat) (s : Guards) : Option State := (seek lim .nil (query n s)).2.2.map (·.last)

/-! ## A full list that still changes -/

/-- `P:15159` of step M41's requests: `3b ≤ a + 7`, `3a + 4b + 3 ≤ 4c`, `2b ≤ 5a + 2c`, and `0 ≤ 3b + 2c + 1`, which always holds. -/
def swap : Guards := [([-1, 3, 0], -7), ([3, 4, -4], 3), ([-5, 2, -2], 0), ([0, -3, -2], -1)]

/-- The search with room for 5 facts, in its first round, after so many divisors of the second part. -/
def step (k : Nat) : Option State := last? { facts := 5, rounds := 1, second := some k } 3 swap

/-- **The search reaches a full list where a cut still changes the facts.** After two divisors there are five facts, which is the limit. The third divisor gives
`a + 2b + 2 ≤ 2c`, which implies the guard `2b ≤ 5a + 2c`. The guard leaves and the new fact comes, so there are five again. -/
theorem displaced :
    (step 2).map (fun st => (st.facts.length, st.dominated, st.lines.length)) = some (5, 1, 0) ∧
    (step 3).map (fun st => (st.facts.length, st.dominated, st.lines.length)) = some (5, 2, 2) ∧
    (step 2).map (·.facts.map (·.row)) = some [([-1, 3, 0], -7), ([3, 4, -4], 3), ([-5, 2, -2], 0), ([-1, 0, 0], 0), ([0, -1, 0], 0)] ∧
    (step 3).map (·.facts.map (·.row)) = some [([-1, 3, 0], -7), ([3, 4, -4], 3), ([-1, 0, 0], 0), ([0, -1, 0], 0), ([1, 2, -2], 2)] := by decide +kernel

/-- The search isn't stuck there, and without dominance it would be. -/
theorem not_stuck :
    (step 2).map (stuck { facts := 5, evict := false }) = some false ∧
    (step 2).map (stuck { facts := 5, evict := false, dominance := false }) = some true := by decide +kernel

/-- **Step M46's early stop loses an answer here.** It stops because the list is full. The search that only stops where nothing can change finds the solution, and
so does the one that never stops. -/
theorem copied_loses :
    ask { facts := 5, early := .copied } 3 swap = .short .skipped (some .facts) ∧ ask { facts := 5 } 3 swap = .point [0, 0, 1] ∧
    ask { facts := 5, early := .never } 3 swap = .point [0, 0, 1] := by decide +kernel

/-- **At equal work the append-only list has no answer here**, and the one with dominance has. Both have the same limits. -/
theorem policies :
    ask { facts := 5, dominance := false } 3 swap = .short .skipped (some .facts) ∧
    ask { facts := 5, dominance := false, early := .never } 3 swap = .stopped .facts ∧
    ask { facts := 5, divisors := 8 } 3 swap = .point [0, 0, 1] := by decide +kernel

/-- **The fact that left keeps its evidence**: the archive is accepted, and the retired guard is still a row that others may name. -/
theorem archive_accepted :
    (step 3).map (fun st => (firstWrong 3 (system (SumFibre.numIx .nil) 0 (query 3 swap)).2 st.lines 0 st.lines, st.lines.map (·.how))) =
      some (none, [.sum [(1, .row 1), (1, .unknown 0)], .div 2 (.line 0)]) := by decide +kernel

/-! ## Four ways to stop -/

/-- `I:3515` of step M34's requests. -/
def quieted : Guards := [([-4, 0, -1], 2), ([-5, -2, 3], 5), ([4, -3, -5], 6)]

/-- **Closed, full, exhausted and skipped are four replies.** For `nested` with 4 facts 18 divisors are all there are, and with 17 the reply says that the
allowance was used up. Without dominance the search stops early when the list is full, and says so. -/
theorem statuses :
    ask {} 3 quieted = .stopped .closed ∧ tried {} 3 quieted = 57 ∧ ask { divisors := 56 } 3 quieted ≠ .stopped .closed ∧
    ask { facts := 4, divisors := 18 } 2 nested = .stopped .facts ∧ tried { facts := 4 } 2 nested = 18 ∧
    ask { facts := 4, divisors := 17 } 2 nested = .short .exhausted (some .facts) ∧
    ask { facts := 5, dominance := false } 2 nested = .short .skipped (some .facts) ∧ tried { facts := 5, dominance := false } 2 nested = 0 ∧
    ask { facts := 5, dominance := false, early := .never } 2 nested = .stopped .facts ∧
    tried { facts := 5, dominance := false, early := .never } 2 nested = 36 := by decide +kernel

/-- **The other limits have their names, and each holds by itself.** An archive without room for a line skips all divisors. With room for one line, the two that a
fact can need don't fit. -/
theorem limits :
    ask { archive := 0 } 2 nested = .short .skipped none ∧ ask { archive := 5 } 2 nested = .archive ∧
    ask { facts := 5, pivots := 20 } 2 nested = .stopped .pivots ∧ ask { facts := 5, rounds := 1 } 2 nested = .stopped .rounds ∧
    ask { facts := 5 } 2 nested = .excluded 5 := by decide +kernel

theorem nested_excl : Excl .nil (query 2 nested) := seek_excl (lim := { facts := 5 }) (by decide +kernel)

/-! ## One allowance, or two -/

/-- `P:38996`: `3b ≤ 5a`, `6 ≤ 5b` and `3b ≤ 5a + 9`. -/
def few : Guards := [([-5, 3], 0), ([0, -5], 6), ([-5, 3], -9)]

def small (divisors : Nat) (second : Option Nat) (early : Early) : Limits := { facts := 6, dominance := false, divisors, second, early }

/-- **An early stop can lose an answer by saving divisors.** With five for both parts, the first part uses them up if it never stops early, and the second one finds
the point without any. If the first part stops early, the second one has some left, and what it finds with them takes the place that a better fact needs. -/
theorem saved :
    ask (small 5 none .never) 2 few = .point [2, 2] ∧ ask (small 5 none .sound) 2 few = .short .skipped (some .facts) ∧
    ask (small 1000 none .never) 2 few = .stopped .facts := by decide +kernel

/-- **With an allowance for each part the two agree**, as `find_early` says for all requests. -/
theorem separate :
    ask (small 5 (some 5) .never) 2 few = .short .exhausted (some .facts) ∧ ask (small 5 (some 5) .sound) 2 few = .short .skipped (some .facts) ∧
    ask (small 5 (some 0) .never) 2 few = .point [2, 2] ∧ ask (small 5 (some 0) .sound) 2 few = .point [2, 2] := by decide +kernel

theorem separate_all (lim : Limits) (k : Nat) (n : Nat) (s : Guards) :
    (seek { lim with second := some k, early := .sound } .nil (query n s)).1.answer =
      (seek { lim with second := some k, early := .never } .nil (query n s)).1.answer :=
  (find_early (lim := { lim with second := some k, early := .sound }) rfl (.inl rfl)).1

/-- A request with a result, from the finder's point. -/
theorem few_result : ∃ v, Total v ∧ Derives .nil (query 2 few) v := seek_result (lim := small 5 (some 0) .sound) (by decide +kernel) (by decide +kernel)

/-! ## Large coefficients -/

/-- `2c · a = 2c · b + c`, without a solution, and the same with `2c`, which has one. -/
def family (c d : Int) : Guards := [([2 * c, -2 * c], -d), ([-2 * c, 2 * c], d)]

/-- **A coefficient of 2,000,000 costs no more than the allowance.** Step M46 has no answer for this system, since the divisor 2,000,000 is far away. Here the
second part finds one after the allowance is used up, because it divides its sums by what their coefficients share. -/
theorem large :
    ask { divisors := 20 } 2 (family 1000000 1000000) = .excluded 2 ∧ tried { divisors := 20 } 2 (family 1000000 1000000) = 20 ∧
    ask { divisors := 0 } 2 (family 1000000 2000000) = .point [1, 0] := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M63Joined.walk_paid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.walk_paid
/--
info: 'Cleap.Bridge.M63Joined.stuck_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.stuck_add
/--
info: 'Cleap.Bridge.M63Joined.rounds_early' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.rounds_early
/--
info: 'Cleap.Bridge.M63Joined.rounds_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.rounds_good
/--
info: 'Cleap.Bridge.M63Joined.rounds_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.rounds_live
/--
info: 'Cleap.Bridge.M63Joined.rounds_archive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.rounds_archive
/--
info: 'Cleap.Bridge.M63Joined.find_divisors' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.find_divisors
/--
info: 'Cleap.Bridge.M63Joined.find_whole' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.find_whole
/--
info: 'Cleap.Bridge.M63Joined.find_early' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.find_early
/--
info: 'Cleap.Bridge.M63Joined.find_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.find_keeps
/--
info: 'Cleap.Bridge.M63Joined.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.seek_excl
/--
info: 'Cleap.Bridge.M63Joined.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.seekValue_excl
/--
info: 'Cleap.Bridge.M63Joined.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M63Joined.seek_result
/--
info: 'Cleap.Bridge.M63Tests.displaced' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms displaced
/--
info: 'Cleap.Bridge.M63Tests.saved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms saved
/--
info: 'Cleap.Bridge.M63Tests.separate_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms separate_all

end Cleap.Bridge.M63Tests
