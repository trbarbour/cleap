import Cleap.Bridge.M108Client
import Cleap.Bridge.M126Order

/-!
# Cleap.Bridge.M126Tests: unused lines with other guards, with wrong rows, doubled, and needed only through a zero multiplier (step M126)

doc/TASK-LEAN-AFTER-976.md M126; doc/reports/REPORT-M126.md. The request is that of step M108: `crowd` has five guards and six rows, and guards 1 and 2 contradict each other. The kernel checks every line here.
Guards, lines and rows are counted from 0.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint (system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation Line Src Rule Refused Why checkGuards checkValue)
open Cleap.Bridge.M88Plan (named)
open Cleap.Bridge.M98Source Cleap.Bridge.M101Prune Cleap.Bridge.M108Support
open Cleap.Bridge.M108Client Cleap.Bridge.M126Order

namespace Cleap.Bridge.M126Tests

local notation "crowd!" => crowd.negQuery.body
local notation "ρc" => Inp.env crowd.input

/-- `1 ≤ 0`, from guard 1 and twice guard 2. -/
def clash : Line := ⟨.sum [(1, .row 2), (2, .row 3)], ([0, 0, 0], 1)⟩
/-- What guard 4 says: `t + 2 ≤ 0`. -/
def four : Line := ⟨.sum [(1, .row 5)], ([0, 0, 1], 2)⟩

/-- The two orders at a derivation: the support as it is, and that of the needed lines. -/
noncomputable def orders (D : Derivation) : Support × Support := (guardSupport crowd! D, guardSupport crowd! (compact D))

/-! ## Accepted, with a line that nothing needs -/

/-- Line 0 is right, and nothing needs it. -/
def spare : Derivation := ⟨[four, clash], .line 1⟩
/-- The same with guard 3, which says what guard 2 says. -/
def spareTwin : Derivation := ⟨[⟨.sum [(1, .row 4)], ([-1, 1, 0], 0)⟩, clash], .line 1⟩

/-- **The orders differ**: read first, the support has a guard that only the unused line names. An equal guard counts as another one. -/
theorem fewer : [spare, spareTwin].map (checkGuards ρc crowd!) = [none, none] ∧
    [spare, spareTwin].map orders = [(⟨[1, 2, 4], false⟩, ⟨[1, 2], false⟩), (⟨[1, 2, 3], false⟩, ⟨[1, 2], false⟩)] := by decide +kernel

/-- **And both are enough**, by theorem: whatever the guards outside are, there is no result. -/
theorem spare_enough : Enough ρc crowd! ⟨[1, 2, 4], false⟩ ∧ Enough ρc crowd! ⟨[1, 2], false⟩ := by
  have h : orders spare = (⟨[1, 2, 4], false⟩, ⟨[1, 2], false⟩) := by decide +kernel
  have := both_enough (ρ := ρc) (e := crowd!) (D := spare) (by decide +kernel)
  rw [show guardSupport crowd! spare = _ from congrArg Prod.fst h, show guardSupport crowd! (compact spare) = _ from congrArg Prod.snd h] at this
  exact this

/-- A larger set is enough too. -/
theorem more_enough : Enough ρc crowd! ⟨[0, 1, 2, 3], false⟩ := enough_guards (D := compact spare) (by decide +kernel) (by decide +kernel)

/-! ## Duplicates -/

/-- Lines 0 and 1 are the same, and only line 1 is needed. -/
def doubled : Derivation := ⟨[⟨.sum [(1, .row 3)], ([-1, 1, 0], 0)⟩, ⟨.sum [(1, .row 3)], ([-1, 1, 0], 0)⟩, ⟨.sum [(1, .row 2), (2, .line 1)], ([0, 0, 0], 1)⟩], .line 2⟩
/-- Line 0 has one side of guard 0, and the needed line the other, 0 times. -/
def otherSide : Derivation := ⟨[⟨.sum [(1, .row 1)], ([-1, -1, 1], 4)⟩, ⟨.sum [(1, .row 2), (2, .row 3), (0, .row 0)], ([0, 0, 0], 1)⟩], .line 1⟩

/-- **Here the supports are equal and the rows named are not**: one is named less often, or only one side of an equation is left. -/
theorem same_support : [doubled, otherSide].map (checkGuards ρc crowd!) = [none, none] ∧
    [doubled, otherSide].map (fun D => (named D, named (compact D))) = [([3, 3, 2], [3, 2]), ([1, 2, 3, 0], [2, 3, 0])] ∧
    [doubled, otherSide].map orders = [(⟨[1, 2], false⟩, ⟨[1, 2], false⟩), (⟨[0, 1, 2], false⟩, ⟨[0, 1, 2], false⟩)] := by decide +kernel

/-! ## A zero multiplier -/

/-- The last line takes line 0 not even once, and so it is needed all the same. -/
def zero : Derivation := ⟨[four, ⟨.sum [(1, .row 2), (2, .row 3), (0, .line 0)], ([0, 0, 0], 1)⟩], .line 1⟩

/-- **Zero multipliers have to go first.** After that nothing needs line 0. The other way round guard 4 stays. -/
theorem zero_first : checkGuards ρc crowd! zero = none ∧ compact zero = zero ∧ compact (trim zero) = ⟨[clash], .line 0⟩ ∧
    guardSupport crowd! (trim (compact zero)) = ⟨[1, 2, 4], false⟩ ∧ guardSupport crowd! (compact (trim zero)) = ⟨[1, 2], false⟩ := by decide +kernel

/-- Both are accepted (steps M101 and M108). -/
theorem zero_accepted : checkGuards ρc crowd! (compact (trim zero)) = none ∧ checkGuards ρc crowd! (trim (compact zero)) = none :=
  ⟨compact_check (trim_check zero_first.1), trim_check (compact_check zero_first.1)⟩

/-! ## A wrong line that nothing needs -/

/-- Line 0 names row 99, which isn't there. -/
def noRow : Derivation := ⟨[⟨.sum [(1, .row 99)], ([0, 0, 1], 2)⟩, clash], .line 1⟩
/-- Line 0 says another constant than guard 4. -/
def wrongRow : Derivation := ⟨[⟨.sum [(1, .row 5)], ([0, 0, 1], 3)⟩, clash], .line 1⟩

/-- **Refused as they are, and accepted once the line is gone.** -/
theorem hidden : [noRow, wrongRow].map (checkGuards ρc crowd!) = [some (.line 0 (.noRow 99)), some (.line 0 (.differs ([0, 0, 1], 2)))] ∧
    [noRow, wrongRow].map (fun D => checkGuards ρc crowd! (compact D)) = [none, none] := by decide +kernel

/-- **The supports don't show it.** At `noRow` the two orders agree, since a row that isn't there has no origin. -/
theorem not_shown : [noRow, wrongRow].map orders = [(⟨[1, 2], false⟩, ⟨[1, 2], false⟩), (⟨[1, 2, 4], false⟩, ⟨[1, 2], false⟩)] := by decide +kernel

/-- **`readSupport` checks the original first**, and refuses both with the original's line. -/
theorem refused_first : readSupport (system (numIx ρc) 0 crowd!).1 (system (numIx ρc) 0 crowd!).2 (guardOrigins crowd!) noRow = .error (.line 0 (.noRow 99)) ∧
    readSupport (system (numIx ρc) 0 crowd!).1 (system (numIx ρc) 0 crowd!).2 (guardOrigins crowd!) wrongRow = .error (.line 0 (.differs ([0, 0, 1], 2))) :=
  ⟨read_error.mpr (by decide +kernel), read_error.mpr (by decide +kernel)⟩

theorem accepted_read : readSupport (system (numIx ρc) 0 crowd!).1 (system (numIx ρc) 0 crowd!).2 (guardOrigins crowd!) spare = .ok ⟨[1, 2], false⟩ :=
  read_ok.mpr ⟨by decide +kernel, by decide +kernel⟩

/-! ## The equation of a value -/

/-- Line 0 is the equation of the requested value 3, and nothing needs it. -/
def value3 : Derivation := ⟨[⟨.sum [(1, .row 6)], ([1, 0, 0], -3)⟩, clash], .line 1⟩

/-- **Only the compact derivation shows that the value plays no part.** -/
theorem value_lost : checkValue ρc crowd! (.ofNat 3) value3 = none ∧ valueSupport ρc crowd! (.ofNat 3) value3 = ⟨[1, 2], true⟩ ∧
    valueSupport ρc crowd! (.ofNat 3) (compact value3) = ⟨[1, 2], false⟩ ∧ (checkGuards ρc crowd! value3).isSome = true := by decide +kernel

/-- So it is evidence about every value, which the original isn't. -/
theorem value_any : checkGuards ρc crowd! (compact value3) = none := compact_any value_lost.1 (by rw [value_lost.2.2.1])

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M126Order.support_compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms support_compact
/-- info: 'Cleap.Bridge.M126Order.support_same_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms support_same_iff
/-- info: 'Cleap.Bridge.M126Order.move_compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms move_compact
/-- info: 'Cleap.Bridge.M126Order.trim_prune' depends on axioms: [propext] -/
#guard_msgs in
#print axioms trim_prune
/-- info: 'Cleap.Bridge.M126Order.trim_compact_less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms trim_compact_less
/-- info: 'Cleap.Bridge.M126Order.both_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms both_enough
/-- info: 'Cleap.Bridge.M126Order.both_enough_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms both_enough_value
/-- info: 'Cleap.Bridge.M126Order.compact_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms compact_any
/-- info: 'Cleap.Bridge.M126Order.read_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms read_ok

end Cleap.Bridge.M126Tests
