import Cleap.Bridge.M21Client
import Cleap.Bridge.M42Thin

/-!
# Cleap.Bridge.M42Tests: rows that say nothing new (step M42)

doc/TASK-LEAN-AFTER-625.md M42; doc/reports/REPORT-M42.md. The systems are written as in step M35's tests: `a` is the first unknown, and the hidden ones are `t` at 1
and `s` at 2. A row `(cs, k)` says `cs · x + k ≤ 0`.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M42Thin

namespace Cleap.Bridge.M42Tests

/-! ## Single rows -/

/-- **The three cases**: a row twice, a weaker bound in both orders, and rows that always hold. The rows that are left are as they were. -/
theorem cases_ :
    simple.clean [([1, 1], -3), ([0, 1], -2), ([1, 1], -3)] = [([0, 1], -2), ([1, 1], -3)] ∧
    simple.clean [([1, 1], -4), ([1, 1], -3)] = [([1, 1], -3)] ∧ simple.clean [([1, 1], -3), ([1, 1], -4)] = [([1, 1], -3)] ∧
    simple.clean [([-1, 0], 0), ([0, 0], 0), ([-2, -1], -5), ([], 0)] = [] := by decide

/-- **One unit apart**: `x + y ≤ 3` and `x + y ≤ 4`. The first stays. With the second in its place, `x = 4` would be let in. -/
theorem one_unit :
    simple.clean [([1, 1], -3), ([1, 1], -4)] = [([1, 1], -3)] ∧ Holds [([1, 1], -4)] [4, 0] ∧ ¬ Holds [([1, 1], -3), ([1, 1], -4)] [4, 0] ∧
    stronger ([1, 1], -3) ([1, 1], -4) = true ∧ stronger ([1, 1], -4) ([1, 1], -3) = false := by
  refine ⟨by decide, fun r h => ?_, fun h => absurd (h ([1, 1], -3) (.head _)) (by decide), by decide, by decide⟩
  cases h with
  | head => decide
  | tail _ h => cases h

/-- **A rule that keeps the weaker bound can't be written down**: its proof would have to be this. -/
theorem reversed_rule : ¬ ∀ {s r : Row}, stronger r s = true → ∀ y : List Nat, value s y ≤ 0 → value r y ≤ 0 :=
  fun h => absurd (h (s := ([1], -4)) (r := ([1], -3)) (by decide) [4] (by decide)) (by decide)

/-- **Reversed inequalities**: `x ≤ y` with `y ≤ x`, and `x + y ≤ 3` with `3 ≤ x + y`. The left sides are different, and nothing goes. -/
theorem reversed :
    simple.clean [([1, -1], 0), ([-1, 1], 0)] = [([1, -1], 0), ([-1, 1], 0)] ∧
    simple.clean [([1, 1], -3), ([-1, -1], 3)] = [([1, 1], -3), ([-1, -1], 3)] := by decide

/-- **Next to a row that always holds**: `0 ≤ x` goes. `1 ≤ x`, `x ≤ 0` and `x ≤ y` stay, for each can fail. -/
theorem natural_edge :
    simple.clean [([-1, 0], 0), ([-1, 0], 1), ([1, 0], 0), ([1, -1], 0)] = [([-1, 0], 1), ([1, 0], 0), ([1, -1], 0)] ∧
    0 < value ([-1, 0], 1) [0, 0] ∧ 0 < value ([1, 0], 0) [1, 0] ∧ 0 < value ([1, -1], 0) [1, 0] := by decide

/-- **`0 ≤ 0` goes and `1 ≤ 0` stays**, beside other rows and with a larger constant too. -/
theorem constants :
    simple.clean [([0, 0], 0), ([0, 0], 1), ([1, 0], -2)] = [([0, 0], 1), ([1, 0], -2)] ∧
    simple.clean [([0, 0], 1), ([0, 0], 2)] = [([0, 0], 2)] ∧ ∀ y, ¬ Holds [([0, 0], 1)] y := by
  refine ⟨by decide, by decide, fun y h => ?_⟩
  have : value ([0, 0], 1) y ≤ 0 := h _ (.head _)
  match y with
  | [] => exact absurd this (by decide)
  | [x] => have : (0 : Int) * x + 0 + 1 ≤ 0 := this; omega
  | x :: z :: _ => have : (0 : Int) * x + (0 * z + 0) + 1 ≤ 0 := this; omega

/-! ## What needs more than the simple rules

Each pair of rows below has one that follows from the rest, and `simple` keeps both. -/

/-- * `x ≤ 2` follows from `x + y ≤ 2`, as `y` is natural. `pointwise` finds this.
* The same coefficients with a missing 0 at the end aren't the same to `simple`. The rows of a request always have a coefficient for each unknown.
* `x ≤ 1` is `2 x ≤ 3` for whole numbers. This needs a division.
* `x ≤ z` follows from `x ≤ y` and `y ≤ z` together. This needs two rows. -/
theorem kept_by_simple :
    simple.clean [([1, 0], -2), ([1, 1], -2)] = [([1, 0], -2), ([1, 1], -2)] ∧ pointwise.clean [([1, 0], -2), ([1, 1], -2)] = [([1, 1], -2)] ∧
    simple.clean [([1], -2), ([1, 0], -2)] = [([1], -2), ([1, 0], -2)] ∧ pointwise.clean [([1], -2), ([1, 0], -2)] = [([1, 0], -2)] ∧
    pointwise.clean [([1], -1), ([2], -3)] = [([1], -1), ([2], -3)] ∧
    pointwise.clean [([1, 0, -1], 0), ([1, -1, 0], 0), ([0, 1, -1], 0)] = [([1, 0, -1], 0), ([1, -1, 0], 0), ([0, 1, -1], 0)] := by decide

theorem follow_anyway (x y z : Nat) :
    ((x : Int) + y ≤ 2 → (x : Int) ≤ 2) ∧ (2 * (x : Int) ≤ 3 ↔ (x : Int) ≤ 1) ∧ ((x : Int) ≤ y → (y : Int) ≤ z → (x : Int) ≤ z) :=
  ⟨fun _ => by omega, ⟨fun _ => by omega, fun _ => by omega⟩, fun _ _ => by omega⟩

/-! ## Several eliminations -/

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- What a run shows: the last rows, the numbers of rows at the start and after each link as made and as left, and the places of the links. Or why it stopped. -/
def shown (R : Rule) (n : Nat) (order : List Nat) (s : Guards) (limit : Nat := 100) : Except M35Chain.Stop (List Row × List (Nat × Nat) × List Nat) :=
  (run R limit n order (rows n s)).map fun r => (r.out, r.counts, r.chain.places)

/-- Step M35's driver: the last rows and the numbers of rows. -/
def plain (n : Nat) (order : List Nat) (s : Guards) (limit : Nat := 100) : Except M35Chain.Stop (List Row × List Nat) :=
  (M35Chain.run limit n order (rows n s)).map fun r => (r.out, r.chain.counts)

def lifted (R : Rule) (n : Nat) (order : List Nat) (s : Guards) (y : List Nat) : Option (List Nat) :=
  (run R 100 n order (rows n s)).toOption.map (·.chain.lift y)

/-- Step M35's first example: `s ≤ t`, `t + s ≤ a`, `s ≥ 1`. -/
def atLeastTwo : Guards := [([0, -1, 1], 0), ([-1, 1, 1], 0), ([0, 0, -1], 1)]

/-- **One row is left instead of six**: `2 ≤ a`. The last link makes two rows instead of six, since fewer go into it. -/
theorem atLeastTwo_out :
    plain 3 [2, 1] atLeastTwo = .ok ([([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)], [4, 6]) ∧
    shown simple 3 [2, 1] atLeastTwo = .ok ([([-1], 2)], [(3, 3), (4, 2), (2, 1)], [2, 1]) := ⟨by rfl, by rfl⟩

/-- **The same values and the same hidden numbers**, here by the theorems for all systems. -/
theorem atLeastTwo_same {r : M35Chain.Result (rows 3 atLeastTwo)} {r' : Result simple (rows 3 atLeastTwo)}
    (h : M35Chain.run 100 3 [2, 1] (rows 3 atLeastTwo) = .ok r) (h' : run simple 100 3 [2, 1] (rows 3 atLeastTwo) = .ok r') (m : Nat) :
    (Holds r'.out [m] ↔ Holds r.out [m]) ∧ (Holds r.out [m] → r'.chain.lift [m] = r.chain.lift [m]) :=
  ⟨run_same (.refl _) h' h rfl, run_lift_same h h'⟩

theorem atLeastTwo_lift : lifted simple 3 [2, 1] atLeastTwo [5] = some [5, 1, 1] := by rfl

/-- **All values of the term**, from the one row that is left. -/
theorem atLeastTwo_values (m : Nat) : Derives .nil (query 3 atLeastTwo) (.ofNat m) ↔ 2 ≤ m := by
  have hn : (system (numIx .nil) 0 (query 3 atLeastTwo)).1 = 3 := by decide +kernel
  have hs : (run simple 100 (system (numIx .nil) 0 (query 3 atLeastTwo)).1 [2, 1] (rows 3 atLeastTwo)).map (·.out) = .ok [([-1], 2)] := by rfl
  cases hr : run simple 100 (system (numIx .nil) 0 (query 3 atLeastTwo)).1 [2, 1] (rows 3 atLeastTwo) with
  | error _ => rw [hr] at hs; cases hs
  | ok r =>
    rw [hr] at hs
    have ho : r.out = [([-1], 2)] := Except.ok.inj hs
    rw [derives_iff_visible (by decide +kernel) hr (by decide +kernel) (Total.ofNat m) (PairSound.num?_ofNat m), hn, ho]
    constructor
    · rintro ⟨ys, hl, h⟩
      match ys, hl with
      | [], _ =>
        have : (-1 : Int) * m + 0 + 2 ≤ 0 := h _ (.head _)
        omega
    · intro hm
      exact ⟨[], rfl, holds_cons.mpr ⟨by show (-1 : Int) * m + 0 + 2 ≤ 0; omega, nofun⟩⟩

/-! ## Refusals -/

/-- `s ≤ a`, `t ≤ 1` and `0 ≤ 2 s`. -/
def idle : Guards := [([-1, 0, 1], 0), ([0, 1, 0], -1), ([0, 0, -2], 0)]

/-- **A row that always holds can stop step M35**, by its coefficient. Without it the chain comes to the end. So the other direction of `run_of_run` is false. -/
theorem idle_stops : plain 3 [1, 2] idle = .error (.unsupported 2 1 ⟨1, -2⟩) ∧ (shown simple 3 [1, 2] idle).toOption.map (·.1) = some [] := ⟨by rfl, by rfl⟩

/-- `1 ≤ t`, `s ≤ t`, `t + s ≤ a` and `a + s ≤ 4`. -/
def made : Guards := [([0, -1, 0], 1), ([0, -1, 1], 0), ([-1, 1, 1], 0), ([1, 0, 1], -4)]

/-- **A two that is made by an elimination stays**: `2 s ≤ a` isn't implied by one other row. The refusal is step M35's, and here the row is an earlier one, as
rows were left out. -/
theorem made_stays :
    plain 3 [1, 2] made = .error (.unsupported 2 1 ⟨3, 2⟩) ∧ shown simple 3 [1, 2] made = .error (.unsupported 2 1 ⟨2, 2⟩) ∧
    (shown simple 3 [2, 1] made).toOption.isSome = true := ⟨by rfl, by rfl, by rfl⟩

/-- Step M35's example for the limit. -/
def grows : Guards := [([1, -1, 0], 0), ([0, -1, -1], 1), ([0, -1, 1], 0), ([-1, 1, 0], 0), ([0, 1, 0], -5), ([0, 1, -1], -2)]

/-- **The limit is for the rows as they are made.** The first link makes 12 here too, so 11 is refused. Fewer are left. -/
theorem limited :
    plain 3 [1] grows 11 = .error (.rows 1 0 12) ∧ shown simple 3 [1] grows 11 = .error (.rows 1 0 12) ∧
    (shown simple 3 [1] grows 12).toOption.map (·.2.1) = some [(6, 6), (12, 5)] := ⟨by rfl, by rfl, by rfl⟩

/-- `2 ≤ t`, `t ≤ a`, `a ≤ 1`: no solution. -/
def empty : Guards := [([0, -1, 0], 2), ([-1, 1, 0], 0), ([1, 0, 0], -1)]

/-- **No solution stays no solution**: with all three out, the row `1 ≤ 0` is left, and nothing else. -/
theorem empty_out : (shown simple 3 [2, 1, 0] empty).toOption.map (·.1) = some [([], 1)] ∧
    (plain 3 [2, 1, 0] empty).toOption.map (·.1) = some [([], -1), ([], -1), ([], 1)] :=
  ⟨by rfl, by rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M42Thin.clean_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms clean_iff
/-- info: 'Cleap.Bridge.M42Thin.mem_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_simple
/-- info: 'Cleap.Bridge.M42Thin.simple_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms simple_perm
/-- info: 'Cleap.Bridge.M42Thin.contradiction_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms contradiction_stays
/-- info: 'Cleap.Bridge.M42Thin.simple_lefts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms simple_lefts
/-- info: 'Cleap.Bridge.M42Thin.run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_iff
/-- info: 'Cleap.Bridge.M42Thin.run_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_lift
/-- info: 'Cleap.Bridge.M42Thin.run_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_same
/-- info: 'Cleap.Bridge.M42Thin.run_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_perm
/-- info: 'Cleap.Bridge.M42Thin.run_lift_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_lift_same
/-- info: 'Cleap.Bridge.M42Thin.run_of_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms run_of_run
/-- info: 'Cleap.Bridge.M42Thin.run_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms run_counts
/-- info: 'Cleap.Bridge.M42Thin.derives_iff_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms derives_iff_visible
/-- info: 'Cleap.Bridge.M42Tests.atLeastTwo_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms atLeastTwo_values
/-- info: 'Cleap.Bridge.M42Tests.reversed_rule' does not depend on any axioms -/
#guard_msgs in
#print axioms reversed_rule
/-- info: 'Cleap.Bridge.M42Tests.constants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms constants
/-- info: 'Cleap.Bridge.M42Tests.follow_anyway' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms follow_anyway

end Cleap.Bridge.M42Tests
