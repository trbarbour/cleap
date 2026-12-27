import Cleap.Bridge.M83Tests
import Cleap.Bridge.M93Reuse

/-!
# Cleap.Bridge.M93Tests: reuse of refused and completed sums (step M93)

doc/TASK-LEAN-AFTER-811.md M93; doc/reports/REPORT-M93.md. The kernel runs the finder and the store here. `scripts/m93` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Line)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M83Sums (Limits Halt)
open Cleap.Bridge.M83Tests (Read read tight)
open Cleap.Bridge.M93Store
open Cleap.Bridge.M93Reuse

namespace Cleap.Bridge.M93Tests

/-- The reply, whether the second half was run, and what the store was asked. -/
def ask (way : Way) (bits final : Nat) (n : Nat) (s : Guards) (lim : M63Joined.Limits := {}) : Read × Bool × Hits :=
  let r := seek way ⟨lim, some bits, some final⟩ .nil (query n s)
  (read r.found, r.second.isSome, r.hits)

/-- As step M83 replies. -/
def old (bits final : Nat) (n : Nat) (s : Guards) (lim : M63Joined.Limits := {}) : Read := read (M83Sums.seek ⟨lim, some bits, some final⟩ .nil (query n s)).found

/-! ## A repeated first round -/

/-- **The second half isn't run where it would repeat the first round.** The reply is step M83's. With only a store it is run, and the store knows its last sum. -/
theorem repeated :
    old 8 8 2 tight = .wide none none (.final 10) ∧
    ask { keep := .nothing } 8 8 2 tight = (.wide none none (.final 10), false, {}) ∧
    ask { keep := .refusals, leave := false } 8 8 2 tight = (.wide none none (.final 10), true, ⟨2, 1, 0⟩) ∧
    ask { keep := .nothing, leave := false } 8 8 2 tight = (.wide none none (.final 10), true, {}) := by decide +kernel

/-- `9b + 4 ≤ 5a`, `6a ≤ 3b + 5` and `6b + 2 ≤ 9a`. -/
def later : Guards := [([-5, 9], 4), ([6, -3], -5), ([-9, 6], 2)]

/-- **A refusal alone isn't enough to stop.** The first half ends at a last sum that needs 6 bits, in its second round. The second half has other facts there, and excludes the
request within 4 bits. So `repeats` says no, and it is run. Two of step M83's six exceptions are of this kind. -/
theorem second_answers :
    (M83Sums.seek ⟨{}, some 4, some 4⟩ .nil (query 2 later)).first.ending.rounds = 7 ∧
    (match (M83Sums.seek ⟨{}, some 4, some 4⟩ .nil (query 2 later)).first.told with | .wide h => some h | .said _ => none) = some (.final 6) ∧
    old 4 4 2 later = .told (.excluded 3) ∧ (ask {} 4 4 2 later).1 = .told (.excluded 3) ∧ (ask {} 4 4 2 later).2.1 = true := by decide +kernel

/-- **Too few steps are left.** The first half takes one simplex step. With an allowance of one, the second half has none left and stops for that reason, and so it is
run. With two it isn't. -/
theorem few_steps :
    ask { keep := .nothing } 8 8 2 tight { pivots := 1 } = (old 8 8 2 tight { pivots := 1 }, true, {}) ∧
    (ask { keep := .nothing } 8 8 2 tight { pivots := 2 }).2.1 = false := by decide +kernel

/-! ## The key -/

def a : Row := ([3, -2], 1)
def b : Row := ([-3, 1], 4)

/-- A store that knows `2a + b`, with what it needs and its sum. -/
def stock : Store 2 :=
  let s := Store.empty 2 16
  let k : Key := [(2, .row a), (1, .row b)]
  let e := Entry.empty 2 k
  s.put (s.place k) ((e.withBits e.need).withRow e.says)

/-- What the store says of a key: the bits and the sum. -/
def says (s : Store 2) (k : Key) : Option (Option Nat × Option Row) := (s.find? k (s.place k)).map fun e => (e.1.bits, e.1.row)

/-- **The key is the rows and multipliers in their order.** A row times 2, the same row with half the multiplier, another order and another multiplier are all unknown to
the store, also where the sum would be the same. -/
theorem exact_key :
    says stock [(2, .row a), (1, .row b)] = some (some 4, some ([3, -3], 6)) ∧
    says stock [(2, .row ([6, -4], 2)), (1, .row b)] = none ∧ says stock [(1, .row ([6, -4], 2)), (1, .row b)] = none ∧
    says stock [(1, .row b), (2, .row a)] = none ∧ says stock [(1, .row a), (1, .row b)] = none := by decide +kernel

/-- **An entry holds bits and no verdict**, so one entry serves every limit. -/
theorem any_limit : ((known stock [(2, .row a), (1, .row b)] (stock.place [(2, .row a), (1, .row b)])).1.need.1) = 4 := by decide +kernel

/-- Two archives with the same two lines in another order. -/
def one : List Line := [⟨.sum [(1, .row 0)], a⟩, ⟨.sum [(1, .row 1)], b⟩]
def two : List Line := [⟨.sum [(1, .row 1)], b⟩, ⟨.sum [(1, .row 0)], a⟩]

/-- **Swapped names.** "Line 0" is another row in the other archive, so the same names have another key, and the other names have the same one. A store that asked by names
would give the sum of the wrong rows. -/
theorem swapped :
    keyOf 2 [] one [(2, .line 0), (1, .line 1)] = some [(2, .row a), (1, .row b)] ∧
    keyOf 2 [] two [(2, .line 0), (1, .line 1)] = some [(2, .row b), (1, .row a)] ∧
    keyOf 2 [] two [(2, .line 1), (1, .line 0)] = some [(2, .row a), (1, .row b)] ∧
    Key.sum 2 [(2, .row b), (1, .row a)] = ([-3, 0], 9) := by decide +kernel

/-- A sum that step M23 refuses has no key: for a missing line, and for a negative multiplier. -/
theorem no_key : keyOf 2 [] one [(2, .line 5)] = none ∧ keyOf 2 [] one [(-1, .line 0)] = none ∧ keyOf 2 [] one [(1, .unknown 2)] = none := by decide +kernel

/-- **An entry can't be wrong.** Its type asks for the proof, for every store. -/
theorem entry_right (s : Store 2) (k : Key) (i : Nat) (r : Row) (h : (known s k i).1.row = some r) : r = Key.sum 2 k :=
  ((known s k i).1.row_ok r h).trans (congrArg _ (known s k i).2)

/-! ## For all requests -/

/-- **No way changes a reply**, for every request and all limits. -/
theorem same_all (way : Way) (lim : Limits) (n : Nat) (s : Guards) : (seek way lim .nil (query n s)).found = (M83Sums.seek lim .nil (query n s)).found := find_same

/-- A client that has only the finder's reply. -/
theorem tight_excl : Excl .nil (query 2 tight) := seek_excl (way := {}) (lim := ⟨{}, some 8, some 10⟩) (by decide +kernel)

theorem nested_excl : Excl .nil (query 2 nested) := seek_excl (way := {}) (lim := ⟨{ facts := 5 }, some 4, some 5⟩) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M93Store.keyOf_says' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M93Store.keyOf_says
/--
info: 'Cleap.Bridge.M93Reuse.add_held' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.add_held
/--
info: 'Cleap.Bridge.M93Reuse.rounds_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.rounds_same
/--
info: 'Cleap.Bridge.M93Reuse.finish_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.finish_same
/--
info: 'Cleap.Bridge.M93Reuse.settle_spend' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.settle_spend
/--
info: 'Cleap.Bridge.M93Reuse.later_repeats' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.later_repeats
/--
info: 'Cleap.Bridge.M93Reuse.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.find_same
/--
info: 'Cleap.Bridge.M93Reuse.find_second' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.find_second
/--
info: 'Cleap.Bridge.M93Reuse.skipped_work' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.skipped_work
/--
info: 'Cleap.Bridge.M93Reuse.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.seek_excl
/--
info: 'Cleap.Bridge.M93Reuse.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.seekValue_excl
/--
info: 'Cleap.Bridge.M93Reuse.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M93Reuse.seek_result

end Cleap.Bridge.M93Tests
