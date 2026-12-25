import Cleap.Bridge.M21Point
import Cleap.Bridge.M23Tests
import Cleap.Bridge.M28Reuse

/-!
# Cleap.Bridge.M28Tests: sets with and without holes, their boundaries, and sets that are refused (step M28)

doc/TASK-LEAN-AFTER-554.md M28; doc/reports/REPORT-M28.md. The query `oddRest` is `w + 2u + 2v = 7` with the result `w`, and `even`, `named` are
step M23's derivations. The sets of all 852 recorded derivations about a value are checked by `scripts/m28`.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Client
open Cleap.Bridge.M23Round
open Cleap.Bridge.M23Tests (even named query Case)
open Cleap.Bridge.M28Reuse

namespace Cleap.Bridge.M28Tests

local notation "odd!" => oddRest.negQuery.body
local notation "is!" => checkReach Env.nil oddRest.negQuery.body

/-! ## A set with holes -/

/-- The derivation of 0 without its rows. -/
def evens : Graph := graphOf even

/-- **Its rules give other rows at 2**: the constants -7, -3, 7, 4 become -5, -2, 5, 3, each worked out from the rows of 2. Both divisions
leave a remainder, one of a negative constant. -/
theorem rows_at_two : (redo (valueSystem .nil odd! (.ofNat 2)).1 (valueSystem .nil odd! (.ofNat 2)).2 evens).toOption =
    some { even with lines := [⟨.sum [(1, .row 3), (1, .row 0)], ([2, 2, 0], -5)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -2)⟩,
      ⟨.sum [(1, .row 2), (1, .row 1)], ([-2, -2, 0], 5)⟩, ⟨.div 2 (.line 2), ([-1, -1, 0], 3)⟩,
      ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0, 0], 1)⟩] } := by decide +kernel

theorem evens_set : is! evens ⟨2, [.all, .none]⟩ = true := by decide +kernel

/-- **They can be used again at exactly the even values**, of which there is no end. -/
theorem evens_iff (v : Nat) : (∃ D, graphOf D = evens ∧ checkValue .nil odd! (.ofNat v) D = none) ↔ v % 2 = 0 := by
  have h := checkReach_ok evens_set
  refine (reach_iff h.1 h.2 v).symm.trans ?_
  unfold Reach.has
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one v with e | e <;> rw [e]
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- A value is a result where some numbers satisfy its rows (step M21). -/
theorem result {v : Nat} (y : List Nat) (h : (M21Point.Readable .nil odd! (.ofNat v) && (y.length == (valueSystem .nil odd! (.ofNat v)).1) &&
    (valueSystem .nil odd! (.ofNat v)).2.all (·.holds y)) = true) : Derives .nil odd! (.ofNat v) := by
  have h := Bool.and_eq_true_iff.mp h
  have h1 := Bool.and_eq_true_iff.mp h.1
  exact (M21Point.derives_iff_rows h1.1 (Total.ofNat v)).mpr ⟨y, eq_of_beq h1.2, fun g hg => List.all_eq_true.mp h.2 g hg⟩

/-- **Two accepted values say nothing about the one between them**: 0 and 2 are excluded by the same rules, and 1 is a result. -/
theorem no_interpolation : againAt .nil odd! evens 0 = none ∧ againAt .nil odd! evens 2 = none ∧ Derives .nil odd! (.ofNat 1) :=
  ⟨by decide +kernel, by decide +kernel, result [3, 0, 1] (by decide +kernel)⟩

/-- A period needn't be the least, but it has to be large enough: with 1 the first division leaves a remainder in the step of the constant. -/
theorem periods : is! evens ⟨4, [.all, .none, .all, .none]⟩ = true ∧
    reach .nil odd! evens 1 = .error (.line 1 (.remainder 0 1)) ∧ reachOf .nil odd! evens = some ⟨2, [.all, .none]⟩ := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rfl

/-! ## Boundaries -/

/-- `w ≥ v` in `w + 2u + 2v ≤ 7` leaves nothing for `v > 7`. -/
def large : Graph := ⟨[.sum [(1, .row 3), (1, .row 0)]], .line 0⟩
/-- The same with a division, which isn't needed. -/
def largeHalved : Graph := ⟨[.sum [(1, .row 3), (1, .row 0)], .div 2 (.line 0)], .line 1⟩

/-- **Good from 8 on, and 7 is a result.** With the division the period is 2, and there is no hole (`up_closed`), since the rules don't name
"at most the value". -/
theorem boundary : is! large ⟨1, [.from_ 8]⟩ = true ∧ is! largeHalved ⟨2, [.from_ 4, .from_ 4]⟩ = true ∧
    largeHalved.all (notRow 2) = true ∧ evens.all (notRow 2) = false ∧ evens.all (notRow 3) = false ∧
    ((List.range 12).map fun v => (againAt .nil odd! largeHalved v).isNone) =
      [false, false, false, false, false, false, false, false, true, true, true, true] ∧ Derives .nil odd! (.ofNat 7) :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel, result [0, 0, 7] (by decide +kernel)⟩

/-- **Two sets and four points settle the request for every value.** -/
theorem odd_results (v : Nat) : Derives .nil odd! (.ofNat v) ↔ v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 := by
  constructor
  · intro h
    have h1 : v % 2 ≠ 0 := fun e => by
      obtain ⟨D, -, hD⟩ := (evens_iff v).mpr e
      exact value_excl hD (Total.ofNat v) h
    have h2 : ¬ 8 ≤ v := fun e => checkReach_excl boundary.1 (by
      show (match [Span.from_ 8][v % 1]? with | some s => s.has (v / 1) | none => false) = true
      rw [Nat.mod_one, Nat.div_one]; exact decide_eq_true e) h
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact result [3, 0, 1] (by decide +kernel)
    · exact result [2, 0, 3] (by decide +kernel)
    · exact result [1, 0, 5] (by decide +kernel)
    · exact result [0, 0, 7] (by decide +kernel)

/-! ## Changed rules, and sets that are wrong -/

/-- **Another divisor** in the first division: 3 and 4 don't fit at any value, 0 is refused, and 1 fits but excludes no value. -/
theorem divisors :
    againAt .nil odd! { evens with rules := evens.rules.set 1 (.div 3 (.line 0)) } 0 = some (.line 1 (.remainder 0 2)) ∧
    againAt .nil odd! { evens with rules := evens.rules.set 1 (.div 4 (.line 0)) } 0 = some (.line 1 (.remainder 0 2)) ∧
    againAt .nil odd! { evens with rules := evens.rules.set 1 (.div 0 (.line 0)) } 0 = some (.line 1 .byZero) ∧
    reachOf .nil odd! { evens with rules := evens.rules.set 1 (.div 3 (.line 0)) } = none ∧
    reachOf .nil odd! { evens with rules := (evens.rules.set 1 (.div 1 (.line 0))).set 3 (.div 1 (.line 2)) } = some ⟨1, [.none]⟩ := by
  decide +kernel

/-- **A set with one value more is refused**, and so is one with a value less, a period that is too small, or none. -/
theorem wrong_sets : is! evens ⟨2, [.all, .upTo 0]⟩ = false ∧ is! large ⟨1, [.from_ 7]⟩ = false ∧ is! large ⟨1, [.from_ 9]⟩ = false ∧
    is! evens ⟨1, [.all]⟩ = false ∧ is! evens ⟨0, []⟩ = false ∧ is! evens ⟨2, [.all]⟩ = false := by decide +kernel

/-! ## The ten named requests of step M23 -/

/-- In the order of `named`. The second derivation (A:645 at 3) uses two of its lines twice. -/
def sets : List Reach :=
  [⟨1, [.all]⟩, ⟨4, [.upTo 0, .upTo 0, .upTo 0, .upTo 0]⟩, ⟨1, [.upTo 3]⟩, ⟨2, [.upTo 0, .none]⟩, ⟨2, [.upTo 0, .none]⟩,
    ⟨20, .upTo 0 :: List.replicate 19 .none⟩, ⟨1, [.upTo 0]⟩, ⟨1, [.all]⟩, ⟨1, [.upTo 3]⟩, ⟨1, [.upTo 3]⟩]

theorem named_sets : (named.zip sets).all (fun p => checkReach .nil p.1.term (graphOf p.1.derivation) p.2) = true ∧
    (named.map fun c => product (graphOf c.derivation).rules) = [4, 16, 2, 2, 2, 600, 3, 2, 2, 4] := by decide +kernel

/-- **From one value to the request as a whole**: the derivation of A:10830 names the equation, so step M23 refuses it as one about the guards.
Its rules can be used at every value all the same, and so there is no result. -/
theorem whole : ∀ c, named.head? = some c → c.derivation.below 4 = false ∧ Cleap.Bridge.AbsRules.Excl .nil c.term := by
  intro c hc
  have h : named.head?.all (fun c => checkReach .nil c.term (graphOf c.derivation) ⟨1, [.all]⟩ && !c.derivation.below 4) = true := by
    decide +kernel
  rw [hc] at h
  have h := Bool.and_eq_true_iff.mp h
  have h1 := checkReach_ok h.1
  exact ⟨Bool.not_eq_true' _ |>.mp h.2, reach_none h1.1 h1.2 fun r hr => by cases Nat.lt_one_iff.mp hr; rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M28Reuse.again_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.again_iff
/-- info: 'Cleap.Bridge.M28Reuse.lastRow_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.lastRow_iff
/-- info: 'Cleap.Bridge.M28Reuse.class_convex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.class_convex
/-- info: 'Cleap.Bridge.M28Reuse.sums_convex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.sums_convex
/-- info: 'Cleap.Bridge.M28Reuse.up_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.up_closed
/-- info: 'Cleap.Bridge.M28Reuse.down_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.down_closed
/-- info: 'Cleap.Bridge.M28Reuse.reach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.reach_iff
/-- info: 'Cleap.Bridge.M28Reuse.reach_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.reach_excl
/-- info: 'Cleap.Bridge.M28Reuse.reachOf_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.reachOf_complete
/-- info: 'Cleap.Bridge.M28Reuse.checkReach_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.checkReach_excl
/-- info: 'Cleap.Bridge.M28Reuse.reach_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M28Reuse.reach_none

end Cleap.Bridge.M28Tests
