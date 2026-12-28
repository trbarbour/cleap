import Cleap.Bridge.LU3Client
import Cleap.Bridge.M148Client
import Cleap.Bridge.M157Reached
import Cleap.Bridge.M7Client

/-!
# Cleap.Bridge.M157Tests: amounts from the derivations that the search finds (step M157)

doc/TASK-LEAN-AFTER-1201.md M157; doc/reports/REPORT-M157.md. **No derivation here is written or changed by hand**, except where the name says so. `m157_found` runs the search while this file is built, with 1,024 bits for every
sum, and stops the build if it finds anything else. Every other statement is computed by the kernel. Inputs are counted from the last one, as in `M148Tests`.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable Cleap.Bridge.LU3Client Cleap.Bridge.M148Client Cleap.Bridge.M148Short Cleap.Bridge.M157Reached
open Cleap.Bridge.M23Round (Derivation Line Src Rule Refused Why)
open Cleap.Bridge.AbsRules (Excl)

namespace Cleap.Bridge.M157Tests

local notation "desk!" => desk.negQuery.body
local notation "shifts!" => shifts.negQuery.body
local notation "start!" => start.negQuery.body
local notation "parity!" => M7Client.parity.negQuery.body
noncomputable abbrev at_ (d : Desk) := Inp.env d.input
noncomputable abbrev sh (need budget : Nat) := Inp.env (shifts.input need budget)
noncomputable abbrev st (ready late close : Nat) := Inp.env (start.input ready late close)

def short7 : Desk := { base with needWed := 10 }
def short1 : Desk := { base with budget := 49 }

/-! ## What the search finds -/

/-- Seven rows of the desk: the budget, three times each day's need, and Cyn's and Ben's hours in all. The last row says `k ≤ 0`. -/
def desk7 : Derivation := ⟨[⟨.sum [(1, .row 31), (3, .row 27), (3, .row 26), (3, .row 25), (3, .row 24), (1, .row 30), (1, .row 29)], (List.replicate 12 0, 7)⟩], .line 0⟩
def desk1 : Derivation := ⟨[⟨.sum [(1, .row 31), (3, .row 27), (3, .row 26), (3, .row 25), (3, .row 24), (1, .row 30), (1, .row 29)], (List.replicate 12 0, 1)⟩], .line 0⟩
/-- A budget of 18 pays for 3 shifts, `5 · s ≤ 18`, and those cover 6 hours. -/
def three : Derivation := ⟨[⟨.div 5 (.row 1), ([1], -3)⟩, ⟨.sum [(2, .line 0), (1, .row 0)], ([0], 1)⟩], .line 1⟩
def plain : Derivation := ⟨[⟨.sum [(2, .row 1), (5, .row 0)], ([0], 5)⟩], .line 0⟩
/-- `2a = 2b + 1`: half of it is `a ≤ b`. -/
def halved : Derivation := ⟨[⟨.div 2 (.row 1), ([-1, 1], 0)⟩, ⟨.sum [(2, .line 0), (1, .row 2)], ([0, 0], 1)⟩], .line 1⟩
def closes : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 0)], ([0], 3)⟩], .line 0⟩

section Found

open Lean Meta Elab

/-- The derivation that `#logic_neg_find` puts together with 1,024 bits for every sum, once the kernel has accepted it. -/
def derivation (t : Lean.Term) : TermElabM Derivation := do
  match ← NegFind.direct (← NegShow.ask t) { NegFind.limits with caps := { table := 1024, rounds := 1024, final := 1024 } } with
  | .ok (.no _ _ _ D) => return D
  | .ok (.yes ..) => throwError "{t}: there is a result"
  | .error w => throwError "{t}: {w.text}"

/-- `m157_found e : D`: the build stops unless the search answers the request `e` with the derivation `D`, a program without effects. -/
-- The word carries the step's name because a command's word is reserved in every file that imports this one.
elab "m157_found " e:term " : " d:ident : command => Command.liftTermElabM do
  let D ← derivation e
  unless ← isDefEq (toExpr D) (← Term.elabTerm d (some (mkConst ``Derivation))) do throwError "the search finds {repr D}"

end Found

m157_found short7.plan : desk7
m157_found short1.plan : desk1
m157_found (shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩) : three
m157_found (shifts.replyAny (Request.any (shifts.input 9 20)) ⟨0, defaultSchedule, 2⟩) : plain
m157_found (M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) ⟨0, defaultSchedule, 2⟩) : halved
m157_found (start.replyAny (Request.any (start.input 9 2 6)) ⟨0, defaultSchedule, 2⟩) : closes
/-- error: the search finds { lines := [{ how := Cleap.Bridge.M23Round.Rule.sum -/
#guard_msgs (substring := true) in
m157_found short7.plan : desk1

/-! ## The desk: 7 short and 1 short -/

/-- **The same inequality is behind both**: `3 · (Mon + Tue + Wed + Thu) ≤ ben + cyn + budget`. No number of today is in it. -/
theorem same : weighted? (at_ short7) desk! desk7 = .ok (List.replicate 24 0 ++ [-1, -1, -1, 0, 3, 3, 3, 3], 0) ∧
    weighted? (at_ short1) desk! desk1 = .ok (List.replicate 24 0 ++ [-1, -1, -1, 0, 3, 3, 3, 3], 0) := ⟨rfl, rfl⟩

/-- **The budget**, input 24: exactly 7 more, and exactly 1 more. The list is a plan at the bound, with the outermost hours first. The kernel checks it. -/
theorem budget : amount? (at_ short7) desk! 24 desk7 (some [4, 0, 4, 1, 2, 0, 3, 3, 0, 4, 3, 1]) = .ok (.exactly ⟨⟨24, .atLeast, 59⟩, 7⟩) ∧
    amount? (at_ short1) desk! 24 desk1 (some [2, 1, 2, 1, 3, 0, 3, 2, 1, 3, 2, 2]) = .ok (.exactly ⟨⟨24, .atLeast, 50⟩, 1⟩) := ⟨rfl, rfl⟩

/-- **What that says**: with all other numbers as they are, 59 is enough and nothing less is. -/
theorem budget59 : Least (at_ short7) desk! ⟨⟨24, .atLeast, 59⟩, 7⟩ := amount_ok budget.1
theorem budget50 : Least (at_ short1) desk! ⟨⟨24, .atLeast, 50⟩, 1⟩ := amount_ok budget.2

/-- **The coefficient three.** Wednesday's need, input 29, counts three times in the inequality, so 7 divided by 3 is tightened to 3 hours: from 10 to 7. That is enough. For the budget of 49 it is one hour. -/
theorem need : amount? (at_ short7) desk! 29 desk7 (some [1, 3, 1, 1, 3, 0, 3, 2, 2, 1, 3, 2]) = .ok (.exactly ⟨⟨29, .atMost, 7⟩, 3⟩) ∧
    amount? (at_ short1) desk! 29 desk1 (some [2, 1, 1, 1, 3, 0, 3, 2, 1, 3, 2, 2]) = .ok (.exactly ⟨⟨29, .atMost, 6⟩, 1⟩) := ⟨rfl, rfl⟩

/-- **Two hours less on Wednesday aren't enough**, although 7 divided by 3 is only a little more than 2. -/
theorem not_two : Excl (put (at_ short7) 29 8) desk! := fun _ hv hd => absurd ((amount_ok need.1).least hv hd) (of_decide_eq_true rfl)

/-- What is assumed for Ben's hours, input 26. -/
def others : List Bound := [⟨24, .atMost, 52⟩, ⟨25, .atMost, 8⟩, ⟨28, .atLeast, 5⟩, ⟨29, .atLeast, 10⟩, ⟨30, .atLeast, 4⟩, ⟨31, .atLeast, 6⟩]

/-- **Ben's hours in all: at least 7 more, and no more is said.** The search finds no plan at 15. The plan for another desk doesn't change that. -/
theorem ben : amount? (at_ short7) desk! 26 desk7 none = .ok (.atLeast others ⟨⟨26, .atLeast, 15⟩, 7⟩) ∧
    amount? (at_ short7) desk! 26 desk7 (some [1, 3, 1, 1, 3, 0, 3, 2, 2, 1, 3, 2]) = .ok (.atLeast others ⟨⟨26, .atLeast, 15⟩, 7⟩) := ⟨rfl, rfl⟩

/-- Ada's hours in all aren't in the derivation, so there is no amount for them. -/
theorem ada : amount? (at_ short7) desk! 27 desk7 none = .error (.noInput 7) := rfl

/-- **No need for one day is small enough** where the budget is 10. The bound is -7 for Wednesday, and "14 hours less" would be no advice. -/
theorem never : ∃ as, amount? (at_ { base with budget := 10 }) desk! 29 ⟨[⟨.sum [(1, .row 31), (3, .row 27), (3, .row 26), (3, .row 25), (3, .row 24), (1, .row 30), (1, .row 29)], (List.replicate 12 0, 40)⟩], .line 0⟩ none =
    .ok (.never as ⟨29, .atMost, -7⟩) := ⟨_, rfl⟩

/-! ## Rescaling, by hand -/

/-- The same sum `t` times. -/
def times (t : Int) : Derivation := ⟨[⟨.sum [(t, .row 31), (3 * t, .row 27), (3 * t, .row 26), (3 * t, .row 25), (3 * t, .row 24), (t, .row 30), (t, .row 29)], (List.replicate 12 0, 7 * t)⟩], .line 0⟩

/-- **A multiple of the found derivation gives the same amounts**, though its last constant is 14 or 700. -/
theorem rescaled : (explain? (at_ short7) desk! 24 (times 2)).toOption.map (·.2) = some ⟨⟨24, .atLeast, 59⟩, 7⟩ ∧
    (explain? (at_ short7) desk! 29 (times 2)).toOption.map (·.2) = some ⟨⟨29, .atMost, 7⟩, 3⟩ ∧ (explain? (at_ short7) desk! 24 (times 100)).toOption.map (·.2) = some ⟨⟨24, .atLeast, 59⟩, 7⟩ := ⟨rfl, rfl, rfl⟩

/-! ## An input that cancels -/

/-- **How late the work ends plays no part**, input 1. When it may start and when it has to be over do, by exactly 3 hours. -/
theorem cancels : weighted? (st 9 2 6) start! closes = .ok ([-1, 0, 1], 0) ∧ amount? (st 9 2 6) start! 1 closes none = .error (.noInput 3) ∧
    amount? (st 9 2 6) start! 0 closes (some [7]) = .ok (.exactly ⟨⟨0, .atLeast, 9⟩, 3⟩) ∧ amount? (st 9 2 6) start! 2 closes (some [4]) = .ok (.exactly ⟨⟨2, .atMost, 6⟩, 3⟩) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Exact integer bound tightening -/

/-- **Through a division**: 18 pays for 3 shifts, so 6 hours can be covered and not 7. One hour less is exactly enough. -/
theorem covered : amount? (sh 7 18) shifts! 1 three (some [3]) = .ok (.exactly ⟨⟨1, .atMost, 6⟩, 1⟩) := rfl

/-- **For the budget the same derivation gives nothing**: it divides the budget's own guard by 5, which is no whole number for every budget. So the extraction fails, and no amount is shown. -/
theorem withheld : amount? (sh 7 18) shifts! 0 three none = .error (.refused (.line 1 (.remainder 1 (-1)))) ∧ weighted? (sh 7 18) shifts! three = .error (.refused (.line 1 (.remainder 1 (-1)))) := ⟨rfl, rfl⟩

/-- **Evidence that divides the other guard, by hand**, does give the budget: exactly 2 more. The search has no reason to look for it. -/
theorem other_cut : amount? (sh 7 18) shifts! 0 ⟨[⟨.div 2 (.row 0), ([-1], 4)⟩, ⟨.sum [(5, .line 0), (1, .row 1)], ([0], 2)⟩], .line 1⟩ (some [4]) = .ok (.exactly ⟨⟨0, .atLeast, 20⟩, 2⟩) := rfl

/-- **A sum can say less than there is to say**: 9 hours need 5 shifts for 25, but the found sum only gives 23, and there is no plan for that. So the word is "at least". -/
theorem weaker : amount? (sh 9 20) shifts! 0 plain none = .ok (.atLeast [⟨1, .atLeast, 9⟩] ⟨⟨0, .atLeast, 23⟩, 3⟩) := rfl

/-! ## No input is responsible -/

/-- **An amount isn't given where none would help**: `2a = 2b + 1` has no result, whatever the input is. -/
theorem odd : amount? (Inp.env (M7Client.parity.input 0)) parity! 0 halved none = .error (.noInput 1) ∧ ∀ ρ' : Env _, Excl ρ' parity! :=
  ⟨rfl, fun _ => always_ok (ρ := Inp.env (M7Client.parity.input 0)) (D := halved) (r := ([0], 1)) rfl rfl⟩

/-! ## Wrong evidence -/

/-- **It is refused before anything else**: the derivation of one desk is none for the other, nor for the base, where there is a plan. A wrong plan only costs the word "exactly". -/
theorem refused : amount? (at_ short1) desk! 24 desk7 none = .error (.refused (.line 0 (.differs (List.replicate 12 0, 1)))) ∧
    amount? (at_ base) desk! 24 desk7 none = .error (.refused (.line 0 (.differs (List.replicate 12 0, -2)))) ∧
    amount? (sh 7 18) shifts! 1 three (some [4]) = .ok (.atLeast [⟨0, .atMost, 18⟩] ⟨⟨1, .atMost, 6⟩, 1⟩) := ⟨rfl, rfl, rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M157Reached.amount_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms amount_ok
/-- info: 'Cleap.Bridge.M157Reached.always_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms always_ok
/-- info: 'Cleap.Bridge.M157Tests.budget59' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms budget59
/-- info: 'Cleap.Bridge.M157Tests.not_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_two

end Cleap.Bridge.M157Tests
