import Cleap.Bridge.M38Tests
import Cleap.Bridge.M48Read

/-!
# Cleap.Bridge.M48Tests: supplied derivations, accepted and refused with a place and a reason (step M48)

doc/TASK-LEAN-AFTER-654.md M48; doc/reports/REPORT-M48.md. The requests come from public commands, and Lean's kernel runs every check. What a changed command says
is tested on copies of this tree, by `scripts/m48/run.sh`.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Client Cleap.Bridge.M38Client
open Cleap.Bridge.M23Round
open Cleap.Bridge.M48Reason
open Cleap.Bridge.M38Tests (D669 D0)

namespace Cleap.Bridge.M48Tests

local notation "tight!" => tight.negQuery.body
local notation "loose!" => loose.negQuery.body
local notation "odd!" => oddRest.negQuery.body
local notation "rest!" => restOf.negQuery.body

/-! ## Both scopes -/

theorem tight_none : NoneBy (Inp.env tight.input) tight! D669 := .of (by decide +kernel)
theorem odd_not0 : NotBy (Inp.env oddRest.input) odd! (.ofNat 0) D0 := .of (by decide +kernel) (Total.ofNat 0)

/-- **From one value to every value** only where the derivation names no row of the equation, as `D669` does and `D0` doesn't: `oddRest` has the result 1. -/
theorem to_every_value : NoneBy (Inp.env tight.input) tight! D669 ∧ D0.below 2 = false ∧ ¬ NoneBy (Inp.env oddRest.input) odd! D0 :=
  ⟨NotBy.none (v := .ofNat 5) (.of (by decide +kernel) (Total.ofNat 5)) (by decide +kernel), by decide,
    fun h => (h.checks ▸ (by decide +kernel : checkGuards (Inp.env oddRest.input) odd! D0 ≠ none)) rfl⟩

/-! ## Borrowed for the wrong goal -/

/-- **A valid derivation is about its own request.** At another value, another query, another public input, or for every value, the first line that names a changed row is refused. -/
theorem borrowed :
    checkValue (Inp.env oddRest.input) odd! (.ofNat 2) D0 = some (.line 0 (.differs ([2, 2, 0], -5))) ∧
    checkGuards (Inp.env loose.input) loose! D669 = some (.line 0 (.differs ([0, -2, 2], -4))) ∧
    checkValue (Inp.env (restOf.input 8)) rest! (.ofNat 0) D0 = some (.line 0 (.differs ([2, 2, 0], -8))) ∧
    checkGuards (Inp.env oddRest.input) odd! D0 = some (.line 0 (.noRow 3)) ∧
    checkGuards (Inp.env oddRest.input) odd! D669 = some (.line 0 (.noRow 2)) := by decide +kernel

/-- `D0` with lines 1 and 3 wrong. -/
def two : Derivation := { D0 with lines := (D0.lines.set 1 ⟨.div 2 (.line 0), ([1, 1, 0], -4)⟩).set 3 ⟨.div 0 (.line 2), ([-1, -1, 0], 4)⟩ }

/-- **The first of two wrong lines is named**, and by `check_line` that is a statement about the lines: line 0 follows, and line 1 doesn't, since −7 halved goes up to −3. -/
theorem first_of_two : (∃ l, two.lines[1]? = some l ∧
      wrong 3 (find 3 (valueSystem .nil odd! (.ofNat 0)).2 two.lines 1) l = some (.differs ([1, 1, 0], -3))) ∧
    ∀ j l, j < 1 → two.lines[j]? = some l → wrong 3 (find 3 (valueSystem .nil odd! (.ofNat 0)).2 two.lines j) l = none :=
  check_line.mp (by decide +kernel)

/-- Every line of `D0` follows, and `u + v ≤ 3` is no contradiction. -/
theorem wrong_end : ∀ j l, D0.lines[j]? = some l → wrong 3 (find 3 (valueSystem .nil odd! (.ofNat 0)).2 D0.lines j) l = none :=
  (check_last (D := { D0 with last := .line 1 }) (w := .holds (-3)) |>.mp (by decide +kernel)).1

/-! ## A value that isn't total -/

/-- **The value has to be total.** The undefined value is a result of every term, and the check passes there. So `NotBy` can't be stated for it, whatever the derivation. -/
theorem undefined : checkValue (Inp.env tight.input) tight! .bot D669 = none ∧ ∀ D, ¬ NotBy (Inp.env tight.input) tight! .bot D :=
  ⟨by decide +kernel, fun _ h => h.excluded .bot⟩

/-! ## What is read is what was computed -/

/-- One refusal for each reason, at a line and at the end. -/
def reasons : List Refused :=
  [.line 0 (.noRow 5), .line 1 (.width 2 3), .line 2 (.noUnknown 4), .line 3 (.notEarlier 7), .line 4 (.negative (-2)), .line 5 .byZero, .line 6 (.remainder 1 (-3)),
    .line 7 (.differs ([1, -2, 0], -5)), .last (.leftover 2 (-1)), .last (.holds 0)]

/-- The number of a reason. A new reason has no case here, and then `reasons` has to grow. -/
def index : Why → Nat
  | .noRow _ => 0 | .width .. => 1 | .noUnknown _ => 2 | .notEarlier _ => 3 | .negative _ => 4 | .byZero => 5 | .remainder .. => 6 | .differs _ => 7 | .leftover .. => 8 | .holds _ => 9

theorem reasons_all : reasons.map (fun | .line _ w | .last w => index w) = List.range 10 := by decide

def reason (i : Nat) : Option Refused := reasons[i]?

open Lean Meta in
/-- **Each is read back as it is**, from a term that has to be reduced first. -/
def readsBack (i : Nat) : MetaM Bool := return (← M48Read.readCheck (mkApp (mkConst ``reason) (mkNatLit i))) == reason i

/-- info: [true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval (List.range 10).mapM readsBack

/-- info: true -/
#guard_msgs in
#eval return (← M48Read.readCheck (← Lean.Meta.mkAppOptM ``Option.none #[Lean.mkConst ``Refused])).isNone

/--
info: line 0 is the first that doesn't follow: it uses row 5, and the request has no such row
line 1 is the first that doesn't follow: row 2 has 3 coefficients, which isn't the number of unknowns
line 2 is the first that doesn't follow: it uses unknown 4, and the request has no such unknown
line 3 is the first that doesn't follow: it uses line 7, which isn't an earlier line
line 4 is the first that doesn't follow: the multiplier -2 is negative
line 5 is the first that doesn't follow: it divides by zero
line 6 is the first that doesn't follow: the divisor doesn't divide -3, the coefficient of unknown 1
line 7 is the first that doesn't follow: what follows is another row: [1, -2, 0] with the constant -5
every line follows, and the end isn't a contradiction: unknown 2 has the coefficient -1 there, so a large number satisfies the row
every line follows, and the end isn't a contradiction: the row says 0 ≤ 0 where every unknown is 0, which is no contradiction
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (reasons.map Refused.text))

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M48Reason.check_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M48Reason.check_line
/-- info: 'Cleap.Bridge.M48Reason.check_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M48Reason.check_last
/-- info: 'Cleap.Bridge.M48Reason.NoneBy.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M48Reason.NoneBy.of
/-- info: 'Cleap.Bridge.M48Reason.NotBy.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M48Reason.NotBy.of
/-- info: 'Cleap.Bridge.M48Reason.NotBy.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M48Reason.NotBy.none

end Cleap.Bridge.M48Tests
