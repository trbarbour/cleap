import Cleap.Bridge.M28Tests
import Cleap.Bridge.M37One

/-!
# Cleap.Bridge.M37Tests: one remainder, and claims that are refused (step M37)

doc/TASK-LEAN-AFTER-588.md M37; doc/reports/REPORT-M37.md. The query `oddRest` is `w + 2u + 2v = 7` with the result `w`, whose results are 1, 3,
5 and 7 (`M28Tests.odd_results`). `named` are step M23's derivations. The costs are measured by `scripts/m37`.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Client
open Cleap.Bridge.M23Round
open Cleap.Bridge.M23Tests (named query Case)
open Cleap.Bridge.M28Reuse
open Cleap.Bridge.M28Tests (evens large largeHalved)
open Cleap.Bridge.M37One

namespace Cleap.Bridge.M37Tests

local notation "odd!" => oddRest.negQuery.body

def mod2 (r : Nat) (h : r < 2 := by decide) : Class := ⟨2, r, h⟩

/-! ## One remainder -/

/-- **One claim, and all even values are excluded.** -/
theorem evens_excluded (t : Nat) : ¬ Derives .nil odd! (.ofNat (2 * t)) := by
  have := one_excl (ρ := .nil) (e := odd!) (g := evens) (K := mod2 0) (S := .all) (by decide +kernel) (t := t) rfl
  rwa [show (mod2 0).at t = 2 * t from Nat.zero_add _] at this

/-- The claim about the even values, as a client keeps it. -/
def evenClaim : Checked .nil odd! := ⟨evens, mod2 0, .all, by decide +kernel⟩

/-- **A client asks about single values.** 1 is a result and 9 isn't, and the claim says the same about both: nothing. -/
theorem asked : [0, 2, 1000000, 1, 9].map (fun v => (evenClaim.ask v).name) =
    ["excluded", "excluded", "excluded", "other class", "other class"] := by decide +kernel

/-! ## A class with results -/

/-- **The other remainder has the results 1, 3, 5 and 7.** These rules exclude nothing in it, and a claim that they do is refused. -/
theorem odd_class : one .nil odd! evens (mod2 1) = .ok .none ∧ checkOne .nil odd! evens (mod2 1) .all = false ∧ Derives .nil odd! (.ofNat 1) :=
  ⟨by rfl, by decide +kernel, M28Tests.result [3, 0, 1] (by decide +kernel)⟩

/-- Other rules exclude the odd values from 9 on. -/
def lateOdd : Checked .nil odd! := ⟨largeHalved, mod2 1, .from_ 4, by decide +kernel⟩

/-- **Results and excluded values in one class**: 7 is a result, and a claim that has it is refused. -/
theorem mixed_class : [5, 7, 9, 11, 8].map (fun v => (lateOdd.ask v).name) =
    ["not excluded", "not excluded", "excluded", "excluded", "other class"] ∧ Derives .nil odd! (.ofNat 7) ∧
    checkOne .nil odd! largeHalved (mod2 1) .all = false ∧ checkOne .nil odd! largeHalved (mod2 1) (.from_ 3) = false :=
  ⟨by decide +kernel, M28Tests.result [0, 0, 7] (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **No accepted claim covers a result**, for any rules, any class and any span. -/
theorem seven_uncovered {g : Graph} {K : Class} {S : Span} (h : checkOne .nil odd! g K S = true) : (K.has 7 && S.has (7 / K.period)) = false :=
  uncovered_of_derives (M28Tests.result [0, 0, 7] (by decide +kernel)) h

/-! ## Periods -/

def of (P r : Nat) (h : r < P := by decide) : Class := ⟨P, r, h⟩

/-- **A period that isn't a multiple of 2 is refused**, 3 as well as 1: the first division leaves a remainder in the step of the constant. -/
theorem not_dividing : one .nil odd! evens (of 3 0) = .error (.line 1 (.remainder 0 3)) ∧
    one .nil odd! evens (of 1 0) = .error (.line 1 (.remainder 0 1)) ∧ checkOne .nil odd! evens (of 3 0) .all = false := by
  refine ⟨?_, ?_, by decide +kernel⟩ <;> rfl

/-- **Exactly the multiples of 2 are large enough** for these rules. -/
theorem evens_periods (P : Nat) : enough .nil odd! evens P = true ↔ 2 ∣ P := isLeast_iff (by decide +kernel) P

/-- **Large enough isn't least**: 6 will do, and says less. Each of its classes is a third of one by 2. -/
theorem larger : checkOne .nil odd! evens (of 6 4) .all = true ∧ checkOne .nil odd! evens (of 6 3) .none = true ∧
    isLeast .nil odd! evens 6 = false ∧ isLeast .nil odd! evens 2 = true := by decide +kernel

/-- **The least period is one of the rules, not of the values.** Both rules exclude exactly the values from 8 on. The one with a division
needs an even period, and the other none. -/
theorem least_of_rules : isLeast .nil odd! largeHalved 2 = true ∧ isLeast .nil odd! large 1 = true ∧
    one .nil odd! largeHalved (mod2 0) = .ok (.from_ 4) ∧ one .nil odd! largeHalved (mod2 1) = .ok (.from_ 4) ∧
    one .nil odd! large (of 1 0) = .ok (.from_ 8) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩ <;> rfl

/-- **The other kind of error**: 3 divides the coefficients of the unknowns at no value, so these rules can never be used. -/
theorem useless (v : Nat) : againAt .nil odd! { evens with rules := evens.rules.set 1 (.div 3 (.line 0)) } v ≠ none := by
  have h : one .nil odd! { evens with rules := evens.rules.set 1 (.div 3 (.line 0)) } (of 3 0) = .error (.line 1 (.remainder 1 2)) := by rfl
  exact (one_error h).resolve_left (fun h => nomatch h) v

/-! ## Another request -/

/-- `w + 2u + 2v = k` with the result `w`. -/
def sumIs (k : Int) : Tm [] .nat := query 3 [([1, 2, 2], -k), ([-1, -2, -2], k)]

/-- **One number changed in the request**: for 8 the even values have results, among them 2, and the same claim is refused. The odd ones are
excluded now. -/
theorem changed_request : checkOne .nil (sumIs 7) evens (mod2 0) .all = true ∧ checkOne .nil (sumIs 8) evens (mod2 0) .all = false ∧
    checkOne .nil (sumIs 8) evens (mod2 1) .all = true ∧ Derives .nil (sumIs 8) (.ofNat 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine (M21Point.derives_iff_rows (by decide +kernel) (Total.ofNat 2)).mpr ⟨[2, 3, 0], by decide +kernel, fun g hg => ?_⟩
  exact List.all_eq_true.mp (show (valueSystem .nil (sumIs 8) (.ofNat 2)).2.all (·.holds [2, 3, 0]) = true by decide +kernel) g hg

/-! ## Two requests with large periods -/

def far : Option Case := named[5]?

/-- **A:13958**: the least period is 20, against 600 for the product of the divisors. The claim about the remainder 0 covers the value 0 and no
other, so here one class is worth no more than one value. With 10 and 8 the rules don't fit. -/
theorem far_periods : far.all (fun c =>
    let g := graphOf c.derivation
    isLeast .nil c.term g 20 && product g.rules == 600 && checkOne .nil c.term g (of 20 0) (.upTo 0) && !checkOne .nil c.term g (of 20 0) .all &&
    checkOne .nil c.term g (of 20 1) .none && !enough .nil c.term g 10 && !enough .nil c.term g 8) = true ∧ far.isSome = true := by decide +kernel

/-- `x + m · u = m + 1` with the result `x`. -/
def line (m : Nat) : Tm [] .nat := query 2 [([1, (m : Int)], -(m + 1 : Int)), ([-1, -(m : Int)], (m + 1 : Int))]

/-- Two halves, each divided by `m`, and their sum. -/
def halves (m : Nat) : Graph :=
  ⟨[.sum [(1, .row 3), (1, .row 0)], .div m (.line 0), .sum [(1, .row 2), (1, .row 1)], .div m (.line 2), .sum [(1, .line 1), (1, .line 3)]],
    .line 4⟩

/-- **`x + m · u = m + 1`**: the period is `m`, and one claim excludes every multiple of `m`. The remainder 1 has the results 1 and `m + 1`. -/
theorem line_periods : ∀ m ∈ [2, 5, 12, 128], ∀ h : 1 < m, isLeast .nil (line m) (halves m) m = true ∧
    checkOne .nil (line m) (halves m) ⟨m, 0, Nat.lt_of_succ_lt h⟩ .all = true ∧ checkOne .nil (line m) (halves m) ⟨m, 1, h⟩ .none = true := by
  decide +kernel

/-- The same at once for a remainder that isn't 0, and with a period of 13 digits. The set of all remainders couldn't be written down. -/
theorem huge : checkOne .nil (line 1000000000000) (halves 1000000000000) (of 1000000000000 999) .all = true ∧
    checkOne .nil (line 1000000000000) (halves 1000000000000) (of 1000000000000 1) .none = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M37One.one_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.one_iff
/-- info: 'Cleap.Bridge.M37One.one_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.one_all
/-- info: 'Cleap.Bridge.M37One.one_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.one_error
/-- info: 'Cleap.Bridge.M37One.enough_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.enough_iff
/-- info: 'Cleap.Bridge.M37One.isLeast_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.isLeast_iff
/-- info: 'Cleap.Bridge.M37One.one_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.one_excl
/-- info: 'Cleap.Bridge.M37One.value_of_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.value_of_one
/-- info: 'Cleap.Bridge.M37One.uncovered_of_derives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.uncovered_of_derives
/-- info: 'Cleap.Bridge.M37One.Checked.missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.Checked.missing
/-- info: 'Cleap.Bridge.M37One.Checked.outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M37One.Checked.outside
/-- info: 'Cleap.Bridge.M37One.one_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M37One.one_reach

end Cleap.Bridge.M37Tests
