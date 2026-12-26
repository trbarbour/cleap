import Cleap.Bridge.M41Tests
import Cleap.Bridge.M51Retire

/-!
# Cleap.Bridge.M51Tests: search facts that are retired (step M51)

doc/TASK-LEAN-AFTER-654.md M51; doc/reports/REPORT-M51.md. The kernel runs the check and the finder here. `scripts/m51` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Row Line Rule Src Derivation Holds check checkGuards firstWrong)
open Cleap.Bridge.M30Bound (Reply Work Stop)
open Cleap.Bridge.M34Tests (stalled drifting nested)
open Cleap.Bridge.M51Retire

namespace Cleap.Bridge.M51Tests

/-- What a test reads off a reply. -/
inductive Shown where
  | excluded (lines : Nat)
  | point (y : List Nat)
  | stopped (why : Stop)
  | archive
  deriving DecidableEq, Repr

def shown {n : Nat} {gs : List Con} : Found n gs → Shown
  | .replied (.excluded D _) => .excluded D.lines.length
  | .replied (.point y ..) => .point y
  | .replied (.stopped w) => .stopped w
  | .archive => .archive

def after (lim : Limits) (n : Nat) (s : Guards) : Shown := shown (seek lim .nil (query n s)).1

/-- The three ways beside `off`, for a limit of facts. -/
def off (facts : Nat) : Limits := { facts, dominance := false, evict := false }
def dominance (facts : Nat) : Limits := { facts, evict := false }
def evicting (facts : Nat) : Limits := { facts, dominance := false }

/-! ## Dominance -/

/-- **With 5 facts dominance finds what needs 8 without it.** -/
theorem nested_found :
    after (off 5) 2 nested = .stopped .facts ∧ after (off 7) 2 nested = .stopped .facts ∧ after (off 8) 2 nested = .excluded 5 ∧
    after (dominance 4) 2 nested = .stopped .facts ∧ after (dominance 5) 2 nested = .excluded 5 := by decide +kernel

/-- The same for `stalled`, 4 against 7, and for an unknown without an upper bound. -/
theorem others_found :
    after (off 6) 2 stalled = .stopped .facts ∧ after (dominance 4) 2 stalled = .excluded 3 ∧
    after (off 10) 3 drifting = .stopped .facts ∧ after (dominance 6) 3 drifting = .excluded 5 := by decide +kernel

theorem stalled_excl : Excl .nil (query 2 stalled) := seek_excl (lim := dominance 4) (by decide +kernel)

/-! ## Neighbours with a solution -/

/-- **A request with a result keeps it**: two neighbours of `stalled`, and `A:4745`, where step M30 stops. -/
theorem neighbours :
    after (dominance 4) 2 (M41Tests.loosened 0) = .point [1, 1] ∧ after (evicting 4) 2 (M41Tests.loosened 0) = .point [1, 1] ∧
    after {} 2 (M41Tests.loosened 1) = .point [2, 1] ∧ after (dominance 4) 3 M30Tests.solvable = .point [6, 3, 0] := by decide +kernel

theorem solvable_result : ∃ v, Total v ∧ Derives .nil (query 3 M30Tests.solvable) v :=
  seek_result (lim := dominance 4) (by decide +kernel) (by decide +kernel)

/-! ## Eviction can lose an answer -/

/-- **Coverage isn't kept.** With 12 facts, and with 4, the search without eviction has the answer. With it the new facts push each other out until the
rounds are used up. -/
theorem eviction_loses :
    after (off 12) 3 drifting = .excluded 5 ∧ after (evicting 12) 3 drifting = .stopped .rounds ∧
    after (off 4) 3 M30Tests.solvable = .point [6, 4, 0] ∧ after (evicting 4) 3 M30Tests.solvable = .stopped .rounds := by decide +kernel

/-- `a ≤ 3`, derived, and then `b ≤ 5` and `a ≤ 1`. -/
def three : List Fact := [⟨.line 1, ([1, 0], -3), 0⟩, ⟨.row 0, ([0, 1], -5), 0⟩, ⟨.line 3, ([1, 0], -1), 1⟩]

/-- **Dominance and eviction differ in what they lose.** The row `a ≤ 1` pushes out both rows on `a`, itself included, and then it is added. An eviction
takes the oldest derived fact, whatever it says, and never a guard: without `a ≤ 1` the numbers 3 and 0 are a solution that wasn't one. -/
theorem weaker :
    undominated ([1, 0], -1) three = [⟨.row 0, ([0, 1], -5), 0⟩] ∧
    evict three = some [⟨.row 0, ([0, 1], -5), 0⟩, ⟨.line 3, ([1, 0], -1), 1⟩] ∧
    evict (three.drop 1) = some [⟨.row 0, ([0, 1], -5), 0⟩] ∧ evict [⟨.row 0, ([0, 1], -5), 0⟩] = none ∧
    Holds 2 [3, 0] ([0, 1], -5) ∧ ¬ Holds 2 [3, 0] ([1, 0], -1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨rfl, by decide⟩, fun h => absurd h.2 (by decide)⟩

/-! ## An evicted ancestor -/

/-- `P:14649` of step M41's requests: `5a + 4 ≤ 3b`, `4b ≤ 3a + 7` and `3a ≤ 5b + 5`. -/
def chain : Guards := [([5, -3], 4), ([-3, 4], -7), ([3, -5], -5)]

/-- From `4b ≤ 4a + 7` follows `2b ≤ 2a + 3`, from that `b ≤ a + 1`, and with it the first guard fails. -/
def chained : Derivation :=
  ⟨[⟨.sum [(1, .row 1), (1, .unknown 0)], ([-4, 4], -7)⟩, ⟨.div 2 (.line 0), ([-2, 2], -3)⟩, ⟨.div 2 (.line 1), ([-1, 1], -1)⟩,
    ⟨.sum [(3, .line 2), (2, .unknown 0), (1, .row 0)], ([0, 0], 1)⟩], .line 3⟩

/-- What the search has at its end. -/
def last? (lim : Limits) (n : Nat) (s : Guards) : Option State := (seek lim .nil (query n s)).2.2

/-- A line of the archive, and whether it is an active fact. -/
def place (st : State) (i : Nat) : Option (Line × Bool) := (st.lines[i]?).map fun l => (l, st.facts.any (·.src = .line i))

/-- **An evicted fact is used by way of another.** With 6 facts the search finds `chained`. The fact `2b ≤ 2a + 3` was evicted by then, and `b ≤ a + 1`,
whose evidence names it, was still there. -/
theorem evicted_ancestor :
    M30Tests.derivation? (match (seek (evicting 6) .nil (query 2 chain)).1 with | .replied r => r | .archive => .stopped .closed) = some chained ∧
    (last? (evicting 6) 2 chain).map (fun st => (place st 15, place st 43, st.facts.length, st.evicted)) =
      some (some (⟨.div 2 (.line 14), ([-2, 2], -3)⟩, false), some (⟨.div 2 (.line 15), ([-1, 1], -1)⟩, true), 6, 21) := by decide +kernel

theorem chain_excl : Excl .nil (query 2 chain) := seek_excl (lim := evicting 6) (by decide +kernel)

/-- **The archive at the end is accepted**, with every retired line in it. The theorem `rounds_good` says so for all requests. -/
theorem archive_accepted :
    (last? (evicting 6) 2 chain).map (fun st => firstWrong 2 (system (SumFibre.numIx .nil) 0 (query 2 chain)).2 st.lines 0 st.lines) = some none := by decide +kernel

/-- **A deleted reference is refused**: without the evicted line, with a hole in its place, and with a name of a line that isn't there. That is what
would come out if a retired fact took its evidence along. -/
theorem deleted_refused :
    checkGuards .nil (query 2 chain) chained = none ∧
    checkGuards .nil (query 2 chain) { chained with lines := chained.lines.eraseIdx 1 } = some (.line 1 (.notEarlier 1)) ∧
    checkGuards .nil (query 2 chain) { chained with lines := chained.lines.set 1 ⟨.sum [], ([0, 0], 0)⟩ } = some (.line 2 (.differs ([0, 0], 0))) ∧
    checkGuards .nil (query 2 chain) { chained with lines := chained.lines.set 2 ⟨.div 2 (.line 9), ([-1, 1], -1)⟩ } =
      some (.line 2 (.notEarlier 9)) := by decide +kernel

/-! ## Limits -/

/-- **Each limit has its own name**, and none gives an answer. With 5 active facts `nested` needs 6 lines in the archive. -/
theorem limits :
    after { dominance 5 with archive := 5 } 2 nested = .archive ∧ after { dominance 5 with archive := 6 } 2 nested = .excluded 5 ∧
    after { dominance 5 with pivots := 20 } 2 nested = .stopped .pivots ∧ after { dominance 5 with rounds := 1 } 2 nested = .stopped .rounds ∧
    after (dominance 4) 2 nested = .stopped .facts := by decide +kernel

/-- The two lists keep to their limits, also where the search goes round without an end: 144 facts came, and at most 12 were active. -/
theorem kept :
    (last? (evicting 12) 3 drifting).map (fun st => (st.peak, decide (100 < st.added), decide (st.lines.length ≤ 1000))) = some (12, true, true) ∧
    (last? { evicting 12 with archive := 50 } 3 drifting).map (fun st => (st.peak, decide (st.lines.length ≤ 50), st.spent)) = some (12, true, true) := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M51Retire.rounds_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.rounds_good
/--
info: 'Cleap.Bridge.M51Retire.rounds_grows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.rounds_grows
/--
info: 'Cleap.Bridge.M51Retire.Good.holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.Good.holds
/--
info: 'Cleap.Bridge.M51Retire.initial_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.initial_good
/--
info: 'Cleap.Bridge.M51Retire.rounds_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.rounds_live
/--
info: 'Cleap.Bridge.M51Retire.rounds_archive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.rounds_archive
/--
info: 'Cleap.Bridge.M51Retire.dominated_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.dominated_iff
/--
info: 'Cleap.Bridge.M51Retire.evicted_weaker' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.evicted_weaker
/--
info: 'Cleap.Bridge.M51Retire.find_off' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.find_off
/--
info: 'Cleap.Bridge.M51Retire.find_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.find_keeps
/--
info: 'Cleap.Bridge.M51Retire.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.seek_excl
/--
info: 'Cleap.Bridge.M51Retire.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.seekValue_excl
/--
info: 'Cleap.Bridge.M51Retire.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M51Retire.seek_result

end Cleap.Bridge.M51Tests
