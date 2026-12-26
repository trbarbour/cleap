import Cleap.Bridge.M63Tests
import Cleap.Bridge.M83Sums

/-!
# Cleap.Bridge.M83Tests: checks before both kinds of sum, with one limit or two (step M83)

doc/TASK-LEAN-AFTER-754.md M83; doc/reports/REPORT-M83.md. The kernel runs the finder here. `scripts/m83` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Line Rule Derivation total check)
open Cleap.Bridge.M30Bound (Stop start push lowest accept)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M63Tests (swap Shown)
open Cleap.Bridge.M66Width (size formed checkWithin)
open Cleap.Bridge.M66Find (needSum)
open Cleap.Bridge.M83Sums

namespace Cleap.Bridge.M83Tests

/-- What a test reads off a reply. -/
inductive Read where
  | told (s : Shown)
  /-- Sums were refused: the first one in each half, and why there is no answer. -/
  | wide (first second : Option Place) (why : Halt)
  deriving DecidableEq, Repr

def read {n : Nat} {gs : List Con} : Found n gs → Read
  | .told f => .told (M63Tests.shown f)
  | .wide a b _ w => .wide (a.map (·.place)) (b.map (·.place)) w

/-- The limit of the rounds, and the one of the last sum. -/
def ask (bits final : Option Nat) (n : Nat) (s : Guards) (lim : M63Joined.Limits := {}) : Read := read (seek ⟨lim, bits, final⟩ .nil (query n s)).found

/-- The number of refused sums in each half. -/
def refused (bits final : Option Nat) (n : Nat) (s : Guards) (lim : M63Joined.Limits := {}) : Nat × Option Nat :=
  let r := seek ⟨lim, bits, final⟩ .nil (query n s)
  (r.first.ending.last.refused, r.second.map (·.ending.last.refused))

/-! ## How long a cut gets -/

/-- One guard over two unknowns, `7a ≥ 3b + 1` in its form as a row. -/
def one : List Con := [⟨0, [-7, 3], 1⟩]

/-- **A cut can be longer than its fact**: -7 has 3 bits, and its cut for the divisor 4 has -8, with 4. So step M66's report is wrong where it says that a cut
never makes a number longer. One bit more is right, and is what `cutBits` allows. -/
theorem longer :
    total 2 (M23Round.find 2 one [] 0) (M46Allow.cut (.row 0) ([-7, 3], 1) 4).1 = .ok ([-8, 0], 1) ∧
    size (M46Allow.largest ([-7, 3], 1)) = 3 ∧ size 8 = 4 ∧ cutBits ([-7, 3], 1) = 4 := ⟨rfl, by decide +kernel⟩

/-- **The condition on the divisor is needed.** Beyond the largest coefficient a remainder can be as long as the divisor. -/
theorem beyond :
    total 2 (M23Round.find 2 one [] 0) (M46Allow.cut (.row 0) ([-7, 3], 1) 1000).1 = .ok ([-1000, 0], 1) ∧ size 1000 = 10 :=
  ⟨rfl, by decide +kernel⟩

/-! ## One limit, or two -/

/-- `1021 a + 1 ≤ 1019 b` and `1019 b ≤ 1021 a`. -/
def tight : Guards := [([1021, -1019], 1), ([-1021, 1019], 0)]

/-- **The last sum alone is over the common limit.** No sum of the rounds is refused. With a limit of its own for the last sum the exclusion comes back, and the
search needs no second half. -/
theorem last_sum :
    ask (some 8) (some 8) 2 tight = .wide none none (.final 10) ∧ refused (some 8) (some 8) 2 tight = (0, some 0) ∧
    ask (some 8) (some 10) 2 tight = .told (.excluded 1) ∧ ask (some 8) none 2 tight = .told (.excluded 1) ∧
    refused (some 8) (some 10) 2 tight = (0, none) := by decide +kernel

/-- **Three ends that are apart**: an exclusion after refused sums, a last sum that was refused as well, and a search that closed for want of a refused sum. The
last one has no answer with any limit for the last sum. -/
theorem ends :
    ask (some 5) (some 5) 2 nested { facts := 5 } = .told (.excluded 7) ∧ refused (some 5) (some 5) 2 nested { facts := 5 } = (1, some 6) ∧
    ask (some 4) (some 4) 2 nested { facts := 5 } = .wide (some (.bound 0)) (some (.bound 0)) (.final 5) ∧
    ask (some 4) (some 5) 2 nested { facts := 5 } = .told (.excluded 7) ∧
    ask (some 3) none 2 nested { facts := 5 } = .wide (some (.bound 0)) (some (.bound 0)) (.stop .closed) ∧
    ask none none 2 nested { facts := 5 } = .told (.excluded 5) := by decide +kernel

/-! ## A fact that was pushed out -/

/-- **Dominance works under the limit.** In step M63's example a guard is pushed out of a full list. With 4 bits nothing is refused, and the point is the same.
With 3 bits a sum of the second half is refused, and the reply says so. -/
theorem displaced :
    ask (some 4) (some 4) 3 swap { facts := 5 } = .told (.point [0, 0, 1]) ∧ refused (some 4) (some 4) 3 swap { facts := 5 } = (0, some 0) ∧
    ask (some 3) (some 3) 3 swap { facts := 5 } = .wide none (some (.sum [(-1, 1), (-1, 2)])) (.stop .facts) ∧
    ((seek ⟨{ facts := 5, rounds := 1, second := some 3 }, some 4, some 4⟩ .nil (query 3 swap)).second.map fun p =>
      (p.ending.last.st.facts.length, p.ending.last.st.dominated)) = some (5, 2) := by decide +kernel

/-! ## A large multiplier before the sum -/

/-- `m·a + 1 ≤ m·b`, `m·b + 1 ≤ m·c` and `m·c + 1 ≤ m·a`. -/
def cycle (m : Int) : Guards := [([m, -m, 0], 1), ([0, m, -m], 1), ([-m, 0, m], 1)]

/-- The terms of the last sum as they come from the table of the first round, before their common divisor is taken out. -/
def raw (n : Nat) (s : Guards) : List (Int × Src) :=
  match ((start n (M46Allow.initial (system (SumFibre.numIx .nil) 0 (query n s)).2).facts).settle 100).1 with
  | .clash t r => (t.den, r.owner) :: t.parts r
  | _ => []

/-- **The check comes after the common divisor is taken out.** The table's multipliers are 999,966,000,289 each. With them the last sum would need 60 bits, and
with 1 it needs 20. So a limit of 20 bits is enough. The multipliers themselves, and the work for their divisor, have no limit here. -/
theorem multipliers :
    (raw 3 (cycle 999983)).map (·.1) = [999966000289, 999966000289, 999966000289] ∧ (lowest (raw 3 (cycle 999983))).map (·.1) = [1, 1, 1] ∧
    needSum 3 (system (SumFibre.numIx .nil) 0 (query 3 (cycle 999983))).2 [] (raw 3 (cycle 999983)) = 60 ∧
    ask (some 20) (some 20) 3 (cycle 999983) = .told (.excluded 1) ∧ ask (some 20) (some 19) 3 (cycle 999983) = .wide none none (.final 20) := by
  decide +kernel

/-! ## The check of a derivation -/

def rows : List Con := (system (SumFibre.numIx .nil) 0 (query 2 tight)).2

/-- The derivation that `tight` has. -/
def whole : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 0)], ([0, 0], 1)⟩], .line 0⟩

/-- **A check that isn't finished is no verdict.** At 9 bits the same derivation is neither accepted nor refused, and at 10 bits the reply is `accept`'s. A wrong
derivation is refused with step M23's reason, not for its length. -/
theorem replayed :
    check 2 rows whole = none ∧ (∃ b, acceptWithin 2 rows 9 whole = .wide (.replay b)) ∧ (acceptWithin 2 rows 10 whole).answers = true ∧
    checkWithin 10 2 rows ⟨[⟨.sum [(1, .row 0)], ([0, 0], 1)⟩], .line 0⟩ = .made (some (.line 0 (.differs ([1021, -1019], 1)))) := by
  refine ⟨by decide +kernel, ⟨10, by rfl⟩, by decide +kernel, by decide +kernel⟩

/-! ## For all requests -/

/-- **A limit of its own that is at least the common one loses no answer**, for every request, limit and allowance. -/
theorem separate_all (lim : M63Joined.Limits) (bits final : Nat) (h : bits ≤ final) (n : Nat) (s : Guards)
    (ha : (seek ⟨lim, some bits, some bits⟩ .nil (query n s)).found.answers = true) :
    (seek ⟨lim, some bits, some final⟩ .nil (query n s)).found.answers = true :=
  final_more (lim := ⟨lim, some bits, some bits⟩) (final := some final) h ha

/-- A client that has only the finder's reply. -/
theorem tight_excl : Excl .nil (query 2 tight) := seek_excl (lim := ⟨{}, some 8, some 10⟩) (by decide +kernel)

theorem nested_excl : Excl .nil (query 2 nested) := seek_excl (lim := ⟨{ facts := 5 }, some 4, some 5⟩) (by decide +kernel)

theorem swap_result : ∃ v, Total v ∧ Derives .nil (query 3 swap) v := seek_result (lim := ⟨{ facts := 5 }, some 4, some 4⟩) (by decide +kernel) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M83Sums.opening_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.opening_eq
/--
info: 'Cleap.Bridge.M83Sums.rounds_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.rounds_eq
/--
info: 'Cleap.Bridge.M83Sums.rounds_follows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.rounds_follows
/--
info: 'Cleap.Bridge.M83Sums.cut_loads' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.cut_loads
/--
info: 'Cleap.Bridge.M83Sums.cut_width' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.cut_width
/--
info: 'Cleap.Bridge.M83Sums.gated_follows' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M83Sums.gated_follows
/--
info: 'Cleap.Bridge.M83Sums.gated_stuck' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.gated_stuck
/--
info: 'Cleap.Bridge.M83Sums.finish_said' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.finish_said
/--
info: 'Cleap.Bridge.M83Sums.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.find_same
/--
info: 'Cleap.Bridge.M83Sums.find_work' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.find_work
/--
info: 'Cleap.Bridge.M83Sums.final_more' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.final_more
/--
info: 'Cleap.Bridge.M83Sums.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.seek_excl
/--
info: 'Cleap.Bridge.M83Sums.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.seekValue_excl
/--
info: 'Cleap.Bridge.M83Sums.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M83Sums.seek_result

end Cleap.Bridge.M83Tests
