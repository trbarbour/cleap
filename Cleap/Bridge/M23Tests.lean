import Cleap.Bridge.M23Client
import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M23Tests: rounding, the ten named requests, and refused derivations (step M23)

doc/TASK-LEAN-PARALLEL-501.md M23; doc/reports/REPORT-M23.md. The derivations were found by `scripts/m23`; here the kernel checks them.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets)
open Cleap.Bridge.LeastPoint (Con Sol valueSystem system dot)
open Cleap.Bridge.M15Sum (valueSumOk)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Client
open Cleap.Bridge.M23Round

namespace Cleap.Bridge.M23Tests

/-! ## One division (M23.1) -/

/-- `-7 / 2` goes up to `-3`, `7 / 2` to `4`. A divisor 1 changes nothing. -/
theorem ceil_values : [(-7, 2), (7, 2), (-8, 2), (-1, 2), (1, 5), (0, 3), (-7, 1), (7, 1)].map (fun p : Int × Nat => ceil p.1 p.2) =
    [-3, 4, -4, 0, 1, 0, -7, 7] := by decide

theorem divide_ones : ∀ cs : List Int, cs.map (· / ((1 : Nat) : Int)) = cs
  | [] => rfl
  | c :: cs => by rw [List.map_cons, divide_ones cs]; exact congrArg (· :: cs) (Int.ediv_one c)

theorem divide_one (r : Row) : divide 1 r = r := by
  unfold divide ceil Diff.ceilDiv
  rw [divide_ones, Int.natCast_one, Int.ediv_one, Int.neg_neg]

/-- **A row without unknowns can be divided, and that decides nothing**: `7 ≤ 0` becomes `4 ≤ 0`, and `-1 ≤ 0` becomes `0 ≤ 0`. The end of a
derivation reads such a row as it is. -/
theorem constant_rows : divide 2 ([0, 0], 7) = ([0, 0], 4) ∧ divide 2 ([0, 0], -1) = ([0, 0], 0) ∧
    ends ([0, 0], 7) = none ∧ ends ([0, 0], -1) = some (.holds (-1)) := by decide

/-- **By a number that doesn't divide a coefficient, solutions can be gained**: `y ≤ 1` would become `0 ≤ 0`, which 2 satisfies. -/
theorem no_divisor : Holds 1 [2] (divide 2 ([1], -1)) ∧ ¬ Holds 1 [2] ([1], -1) := by
  unfold Holds; decide

/-- A division of a row in fractions is wrong: `7/2` satisfies `2y ≤ 7`, and not `y ≤ 3`. So no multipliers stand for a division. -/
theorem fractions : 2 * 7 + 2 * (-7) ≤ (0 : Int) ∧ ¬ (1 * 7 + 2 * ceil (-7) 2 ≤ (0 : Int)) := by decide

/-! ## Queries from rows -/

def unknown? : (n : Nat) → Nat → Option (Var (natCtx n []) .nat)
  | 0, _ => none
  | _ + 1, 0 => some .here
  | n + 1, j + 1 => (unknown? n j).map .there

/-- `let …; atom &> … &> x`, with the last unknown as the result, as `scripts/m23` builds it. -/
def query (n : Nat) (s : List (List Int × Int)) : Tm [] .nat :=
  lets n (s.foldr (fun (cs, k) e => .guard (.atom .le (cs.zipIdx.filterMap fun (c, j) =>
    if c == 0 then none else (unknown? n j).map (c, ·)) k) e) (match unknown? n 0 with | some x => .var x | none => .failed))

/-- A request, a point in fractions (numbers over a common denominator) that satisfies all its rows, and a derivation. -/
structure Case where
  n : Nat
  system : List (List Int × Int)
  value : Nat
  point : List Nat
  over : Int
  lines : List Line
  last : Src

def Case.term (c : Case) : Tm [] .nat := query c.n c.system
def Case.derivation (c : Case) : Derivation := ⟨c.lines, c.last⟩

/-! ## The ten requests that no sum excludes (M23.3) -/

def named : List Case := [
  -- A:10830 at 0
  ⟨3, [([0, -1, -3], 2), ([1, -1, -1], -9), ([-2, -2, -2], 7), ([2, 2, 2], -7)], 0, [0, 0, 7], 2,
     [⟨.sum [(2, .row 4), (1, .row 2)], ([0, -2, -2], 7)⟩, ⟨.div 2 (.line 0), ([0, -1, -1], 4)⟩,
      ⟨.sum [(2, .row 5), (1, .row 3)], ([0, 2, 2], -7)⟩, ⟨.div 2 (.line 2), ([0, 1, 1], -3)⟩,
      ⟨.sum [(1, .line 3), (1, .line 1)], ([0, 0, 0], 1)⟩], .line 4⟩,
  -- A:645 at 3
  ⟨4, [([2, -3, 1, -2], 7), ([-1, 2, 1, 0], -1), ([-2, -2, -3, 2], 3)], 3, [6, 4, 0, 7], 2,
     [⟨.sum [(2, .row 4), (1, .row 0)], ([0, -3, 1, -2], 13)⟩, ⟨.sum [(1, .row 3), (1, .row 1)], ([0, 2, 1, 0], -4)⟩,
      ⟨.sum [(2, .row 3), (1, .row 2)], ([0, -2, -3, 2], -3)⟩, ⟨.sum [(3, .line 1), (2, .line 0)], ([0, 0, 5, -4], 14)⟩,
      ⟨.sum [(2, .line 1), (2, .line 2)], ([0, 0, -4, 4], -14)⟩, ⟨.div 4 (.line 4), ([0, 0, -1, 1], -3)⟩,
      ⟨.sum [(1, .line 3), (5, .unknown 2)], ([0, 0, 0, -4], 14)⟩, ⟨.div 4 (.line 6), ([0, 0, 0, -1], 4)⟩,
      ⟨.sum [(1, .line 3), (5, .line 5)], ([0, 0, 0, 1], -1)⟩, ⟨.sum [(1, .line 8), (1, .line 7)], ([0, 0, 0, 0], 3)⟩], .line 9⟩,
  -- A:1895 at 3
  ⟨4, [([1, -1, 1, 2], -4), ([-2, 2, 0, -2], 7), ([-2, -2, -2, -3], -6)], 3, [6, 0, 0, 1], 2,
     [⟨.sum [(1, .row 4), (1, .row 0)], ([0, -1, 1, 2], -1)⟩, ⟨.sum [(2, .row 3), (1, .row 1)], ([0, 2, 0, -2], 1)⟩,
      ⟨.div 2 (.line 1), ([0, 1, 0, -1], 1)⟩, ⟨.sum [(1, .line 2), (1, .line 0)], ([0, 0, 1, 1], 0)⟩,
      ⟨.sum [(1, .line 2), (1, .unknown 1)], ([0, 0, 0, -1], 1)⟩, ⟨.sum [(1, .line 3), (1, .unknown 2)], ([0, 0, 0, 1], 0)⟩,
      ⟨.sum [(1, .line 5), (1, .line 4)], ([0, 0, 0, 0], 1)⟩], .line 6⟩,
  -- A:8533 at 0
  ⟨3, [([-3, 2, 1], -2), ([-1, -1, -3], 2), ([-3, -1, -3], -5), ([-1, -2, 0], 1)], 0, [0, 1, 2], 2,
     [⟨.sum [(3, .row 4), (1, .row 0)], ([0, 2, 1], -2)⟩, ⟨.sum [(1, .row 4), (1, .row 1)], ([0, -1, -3], 2)⟩,
      ⟨.sum [(1, .row 4), (1, .row 3)], ([0, -2, 0], 1)⟩, ⟨.div 2 (.line 2), ([0, -1, 0], 1)⟩,
      ⟨.sum [(1, .line 0), (2, .line 1)], ([0, 0, -5], 2)⟩, ⟨.sum [(1, .line 0), (2, .line 3)], ([0, 0, 1], 0)⟩,
      ⟨.sum [(5, .line 5), (1, .line 4)], ([0, 0, 0], 2)⟩], .line 6⟩,
  -- A:9648 at 0
  ⟨4, [([-1, 2, 2, 2], -5), ([-2, -3, -1, -1], 7)], 0, [0, 5, 0, 0], 2,
     [⟨.sum [(1, .row 2), (1, .row 0)], ([0, 2, 2, 2], -5)⟩, ⟨.div 2 (.line 0), ([0, 1, 1, 1], -2)⟩,
      ⟨.sum [(2, .row 2), (1, .row 1)], ([0, -3, -1, -1], 7)⟩, ⟨.sum [(3, .line 1), (1, .line 2)], ([0, 0, 2, 2], 1)⟩,
      ⟨.sum [(1, .line 3), (2, .unknown 2)], ([0, 0, 0, 2], 1)⟩, ⟨.sum [(1, .line 4), (2, .unknown 3)], ([0, 0, 0, 0], 1)⟩], .line 5⟩,
  -- A:13958 at 0
  ⟨4, [([-1, 0, 2, 1], -3), ([1, 2, -3, -2], 4), ([1, -3, -1, -2], -5), ([-1, 1, 2, -3], 4), ([-3, -3, -2, 1], 1)], 0, [0, 4, 2, 11], 5,
     [⟨.sum [(1, .row 5), (1, .row 0)], ([0, 0, 2, 1], -3)⟩, ⟨.sum [(1, .row 6), (1, .row 1)], ([0, 2, -3, -2], 4)⟩,
      ⟨.sum [(1, .row 5), (1, .row 3)], ([0, 1, 2, -3], 4)⟩, ⟨.sum [(3, .row 5), (1, .row 4)], ([0, -3, -2, 1], 1)⟩,
      ⟨.sum [(3, .line 1), (2, .line 3)], ([0, 0, -13, -4], 14)⟩, ⟨.sum [(3, .line 2), (1, .line 3)], ([0, 0, 4, -8], 13)⟩,
      ⟨.div 4 (.line 5), ([0, 0, 1, -2], 4)⟩, ⟨.sum [(13, .line 0), (2, .line 4)], ([0, 0, 0, 5], -11)⟩,
      ⟨.div 5 (.line 7), ([0, 0, 0, 1], -2)⟩, ⟨.sum [(13, .line 6), (1, .line 4)], ([0, 0, 0, -30], 66)⟩,
      ⟨.div 30 (.line 9), ([0, 0, 0, -1], 3)⟩, ⟨.sum [(1, .line 8), (1, .line 10)], ([0, 0, 0, 0], 1)⟩], .line 11⟩,
  -- A:17996 at 0
  ⟨4, [([0, 1, -1, -1], -6), ([-2, 0, 2, -1], -1), ([-1, -3, -1, 1], 7), ([-3, 0, 0, -3], 7), ([-1, 1, 0, 1], -5)], 0, [0, 8, 5, 7], 3,
     [⟨.sum [(2, .row 5), (1, .row 1)], ([0, 0, 2, -1], -1)⟩, ⟨.sum [(1, .row 5), (1, .row 2)], ([0, -3, -1, 1], 7)⟩,
      ⟨.sum [(3, .row 5), (1, .row 3)], ([0, 0, 0, -3], 7)⟩, ⟨.div 3 (.line 2), ([0, 0, 0, -1], 3)⟩,
      ⟨.sum [(1, .row 5), (1, .row 4)], ([0, 1, 0, 1], -5)⟩, ⟨.sum [(3, .line 4), (1, .line 1)], ([0, 0, -1, 4], -8)⟩,
      ⟨.sum [(1, .line 0), (2, .line 5)], ([0, 0, 0, 7], -17)⟩, ⟨.sum [(1, .line 6), (7, .line 3)], ([0, 0, 0, 0], 4)⟩], .line 7⟩,
  -- A:18624 at 0
  ⟨4, [([0, 0, -2, 2], -3), ([1, 2, 2, -3], 7), ([-2, -2, 1, -1], -8), ([0, -2, 2, -1], -1), ([1, 2, 2, -3], 4)], 0, [0, 0, 5, 8], 2,
     [⟨.div 2 (.row 0), ([0, 0, -1, 1], -1)⟩, ⟨.sum [(1, .row 6), (1, .row 1)], ([0, 2, 2, -3], 7)⟩,
      ⟨.sum [(2, .line 1), (2, .row 3)], ([0, 0, 8, -8], 12)⟩, ⟨.sum [(1, .line 2), (8, .line 0)], ([0, 0, 0, 0], 4)⟩], .line 3⟩,
  -- A:15036 at 3
  ⟨4, [([-1, 2, -3, 1], 7), ([-3, 1, 2, -3], 0), ([-2, -1, 2, -1], 0), ([-2, -2, 2, 0], 5)], 3, [6, 5, 6, 0], 2,
     [⟨.sum [(1, .row 4), (1, .row 0)], ([0, 2, -3, 1], 4)⟩, ⟨.sum [(3, .row 4), (1, .row 1)], ([0, 1, 2, -3], -9)⟩,
      ⟨.sum [(2, .row 4), (1, .row 2)], ([0, -1, 2, -1], -6)⟩, ⟨.sum [(2, .row 4), (1, .row 3)], ([0, -2, 2, 0], -1)⟩,
      ⟨.div 2 (.line 3), ([0, -1, 1, 0], 0)⟩, ⟨.sum [(1, .line 0), (2, .line 4)], ([0, 0, -1, 1], 4)⟩,
      ⟨.sum [(1, .line 1), (1, .line 2)], ([0, 0, 4, -4], -15)⟩, ⟨.sum [(1, .line 6), (4, .line 5)], ([0, 0, 0, 0], 1)⟩], .line 7⟩,
  -- C:4679 at 3
  ⟨4, [([-2, -1, -1, -1], 114), ([0, 1, 0, 2], -53), ([2, 1, 2, -2], -116), ([-2, -1, 0, 0], -86)], 3, [6, 0, 163, 53], 2,
     [⟨.sum [(2, .row 4), (1, .row 0)], ([0, -1, -1, -1], 108)⟩, ⟨.sum [(2, .row 5), (1, .row 2)], ([0, 1, 2, -2], -110)⟩,
      ⟨.sum [(1, .row 1), (1, .line 0)], ([0, 0, -1, 1], 55)⟩, ⟨.sum [(1, .row 1), (1, .unknown 1)], ([0, 0, 0, 2], -53)⟩,
      ⟨.div 2 (.line 3), ([0, 0, 0, 1], -26)⟩, ⟨.sum [(1, .line 1), (1, .line 0)], ([0, 0, 1, -3], -2)⟩,
      ⟨.sum [(1, .line 5), (1, .line 2)], ([0, 0, 0, -2], 53)⟩, ⟨.div 2 (.line 6), ([0, 0, 0, -1], 27)⟩,
      ⟨.sum [(1, .line 4), (1, .line 7)], ([0, 0, 0, 0], 1)⟩], .line 8⟩]

/-- The rows of a request hold at a point in fractions. -/
def holdsAt {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (v : Nat) (y : List Nat) (d : Int) : Bool :=
  let s := valueSystem ρ e (.ofNat v)
  decide (0 < d) && (y.length == s.1 && s.2.all fun g => decide (dot g.cs y + d * g.k ≤ 0))

/-- **Then no list of multipliers excludes the value.** -/
theorem no_sum {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Nat} {y : List Nat} {d : Int} (h : holdsAt ρ e v y d = true) (ls : List Int) :
    valueSumOk ρ e (.ofNat v) ls = false := by
  have h := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h.2
  have := M13Sum.no_sum_of_fraction (of_decide_eq_true h.1) (fun g hg => of_decide_eq_true (List.all_eq_true.mp h2.2 g hg)) (eq_of_beq h2.1) ls
  exact Bool.and_eq_false_iff.mpr (.inr this)

def Case.ok (c : Case) : Bool :=
  (checkValue .nil c.term (.ofNat c.value) c.derivation).isNone && holdsAt .nil c.term c.value c.point c.over

theorem named_ok : named.all Case.ok = true := by decide +kernel

/-- **Each of the ten values is excluded, and no list of multipliers can do it**, since its rows hold at a point in fractions. -/
theorem named_excl (c : Case) (hc : c ∈ named) :
    ¬ Derives .nil c.term (.ofNat c.value) ∧ ∀ ls, valueSumOk .nil c.term (.ofNat c.value) ls = false := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp named_ok c hc)
  exact ⟨value_excl (Option.isNone_iff_eq_none.mp h.1) (Total.ofNat _), no_sum h.2⟩

/-! ## A:10830: twice a sum can't be 7 -/

/-- Its guards. The last two say `7 ≤ 2(x + y + z) ≤ 7`. -/
def seven : Tm [] .nat := query 3 [([0, -1, -3], 2), ([1, -1, -1], -9), ([-2, -2, -2], 7), ([2, 2, 2], -7)]

def halves : Derivation := ⟨[⟨.div 2 (.row 2), ([-1, -1, -1], 4)⟩, ⟨.div 2 (.row 3), ([1, 1, 1], -3)⟩,
  ⟨.sum [(1, .line 0), (1, .line 1)], ([0, 0, 0], 1)⟩], .line 2⟩

/-- **The guards alone are enough**, so no value is a result. The derivation is the same whether it is about a value or not. -/
theorem seven_none : Cleap.Bridge.AbsRules.Excl .nil seven ∧ checkValue .nil seven (.ofNat 0) halves = none ∧ halves.below 4 = true := by
  have h : checkValue .nil seven (.ofNat 0) halves = none ∧ halves.below (system (numIx .nil) 0 seven).2.length = true ∧
    halves.below 4 = true := by decide +kernel
  exact ⟨guards_of_value h.2.1 h.1, h.1, h.2.2⟩

/-- **A derivation that names the equation isn't one about the guards**, though its value is excluded: the first case of `named`. -/
theorem needs_equation : (named.head?.map fun c => (checkGuards .nil c.term c.derivation, c.derivation.below 4)) =
    some (some (.line 0 (.noRow 4)), false) := by decide +kernel

/-! ## Refusals, on a query from the public commands (M23.2) -/

local notation "odd!" => oddRest.negQuery.body
/-- The check at the value 0. -/
local notation "zero!" => checkValue Env.nil oddRest.negQuery.body (Val.ofNat 0)

/-- `w` is 0 in `w + 2u + 2v ≤ 7` and in `7 ≤ w + 2u + 2v`: rounded, `u + v ≤ 3` and `4 ≤ u + v`. The unknowns are `v`, `u` and `w`, in this order. -/
def even : Derivation := ⟨[⟨.sum [(1, .row 3), (1, .row 0)], ([2, 2, 0], -7)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -3)⟩,
  ⟨.sum [(1, .row 2), (1, .row 1)], ([-2, -2, 0], 7)⟩, ⟨.div 2 (.line 2), ([-1, -1, 0], 4)⟩,
  ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0, 0], 1)⟩], .line 4⟩

theorem odd_rows : valueSystem .nil odd! (.ofNat 0) = (3, [⟨1, [2, 2, 1], -7⟩, ⟨2, [-2, -2, -1], 7⟩, ⟨0, [0, 0, 1], 0⟩, ⟨0, [0, 0, -1], 0⟩]) := by
  decide +kernel

/-- **0 is excluded, by rounding only**: `v = 7/2` satisfies the rows. The table has no answer today. -/
theorem odd_zero : ¬ Derives .nil odd! (.ofNat 0) ∧ (∀ ls, valueSumOk .nil odd! (.ofNat 0) ls = false) ∧
    M15Sum.isOpen (ruleStatusAt ValRule.libXVChecker oddRest.negTable .nil odd! (.ofNat 0) false false) = true :=
  ⟨value_excl (D := even) (by decide +kernel) (Total.ofNat 0), no_sum (y := [7, 0, 0]) (d := 2) (by decide +kernel), by decide +kernel⟩

/-- **1 is a result (`v = 3`), so every derivation is refused there**, and the one of 0 at its first line. -/
theorem odd_one (D : Derivation) : (checkValue .nil odd! (.ofNat 1) D).isSome = true := by
  have hs : (valueSystem .nil odd! (.ofNat 1)).2.all (fun g => decide (dot g.cs [3, 0, 1] + g.k ≤ 0)) = true := by decide +kernel
  exact check_of_sol (y := [3, 0, 1]) (fun g hg => List.all_eq_true.mp hs g hg) D

theorem wrong_request : checkValue .nil odd! (.ofNat 1) even = some (.line 0 (.differs ([2, 2, 0], -6))) := by decide +kernel

/-- `even` with one line changed. -/
def changed (i : Nat) (l : Line) : Derivation := { even with lines := even.lines.set i l }

/-- **Each wrong line is refused with its place and reason**: a line that comes later, or the line itself; a negative multiplier; a constant
that is rounded down; a divisor 0, or one that leaves a remainder; a row or an unknown that isn't there. -/
theorem wrong_lines :
    zero! (changed 1 ⟨.div 2 (.line 2), ([-1, -1, 0], 4)⟩) = some (.line 1 (.notEarlier 2)) ∧
    zero! (changed 4 ⟨.sum [(1, .line 4)], ([0, 0, 0], 1)⟩) = some (.line 4 (.notEarlier 4)) ∧
    zero! (changed 0 ⟨.sum [(-1, .row 2), (1, .row 0)], ([2, 2, 0], -7)⟩) = some (.line 0 (.negative (-1))) ∧
    zero! (changed 1 ⟨.div 2 (.line 0), ([1, 1, 0], -4)⟩) = some (.line 1 (.differs ([1, 1, 0], -3))) ∧
    zero! (changed 1 ⟨.div 0 (.line 0), ([1, 1, 0], -3)⟩) = some (.line 1 .byZero) ∧
    zero! (changed 1 ⟨.div 3 (.line 0), ([1, 1, 0], -3)⟩) = some (.line 1 (.remainder 0 2)) ∧
    zero! (changed 0 ⟨.sum [(1, .row 9)], ([2, 2, 0], -7)⟩) = some (.line 0 (.noRow 9)) ∧
    zero! (changed 0 ⟨.sum [(1, .unknown 3)], ([2, 2, 0], -7)⟩) = some (.line 0 (.noUnknown 3)) := by decide +kernel

/-- **An end that can hold is refused**: `u + v ≤ 3` holds at 0, `4 ≤ u + v` at a large number. So is a row of another length. -/
theorem wrong_ends :
    zero! { even with last := .line 1 } = some (.last (.holds (-3))) ∧ zero! { even with last := .line 3 } = some (.last (.leftover 0 (-1))) ∧
    zero! { even with last := .line 5 } = some (.last (.notEarlier 5)) ∧ zero! ⟨[], .row 0⟩ = some (.last (.holds (-7))) ∧
    check 2 [⟨1, [2], 1⟩] ⟨[], .row 0⟩ = some (.last (.width 0 1)) := by decide +kernel

/-- **`0 ≤ y` counts**: from `y + 1 ≤ 0` the end follows at once, and an unknown can be taken away from a row before a division. -/
theorem unknowns_count : check 1 [⟨1, [1], 1⟩] ⟨[], .row 0⟩ = none ∧
    check 2 [⟨1, [2, 1], -1⟩, ⟨2, [-1, 0], 1⟩] ⟨[⟨.sum [(1, .row 0), (1, .unknown 1)], ([2, 0], -1)⟩, ⟨.div 2 (.line 0), ([1, 0], 0)⟩,
      ⟨.sum [(1, .line 1), (1, .row 1)], ([0, 0], 1)⟩],
      .line 2⟩ = none := by decide

/-! ## The requested number in the place of its unknown -/

/-- **One row of the equation isn't enough to put the number in.** At `u = 3`, `w = 1` the row "`w` is at least 0" holds, and "at most 0" doesn't.
There `7 ≤ w + 2u` holds, and `7 ≤ 2u`, with 0 for `w`, doesn't. -/
theorem one_direction : Holds 2 [3, 1] ([-2, -1], 7) ∧ ¬ Holds 2 [3, 1] ([-2, 0], 7) ∧ Holds 2 [3, 1] ([0, -1], 0) ∧
    ¬ Holds 2 [3, 1] ([0, 1], 0) := by unfold Holds; decide

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M23Round.div_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.div_iff
/-- info: 'Cleap.Bridge.M23Round.divide_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.divide_iff
/-- info: 'Cleap.Bridge.M23Round.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.check_sound
/-- info: 'Cleap.Bridge.M23Round.value_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.value_excl
/-- info: 'Cleap.Bridge.M23Round.guards_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.guards_excl
/-- info: 'Cleap.Bridge.M23Round.guards_of_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.guards_of_value
/-- info: 'Cleap.Bridge.M23Round.checkValue_of_derives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.checkValue_of_derives
/-- info: 'Cleap.Bridge.M23Round.subst_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M23Round.subst_iff

end Cleap.Bridge.M23Tests
