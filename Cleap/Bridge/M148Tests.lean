import Cleap.Bridge.LU3Client
import Cleap.Bridge.M148Client
import Cleap.Bridge.M148Short
import Cleap.Bridge.M50Numbers

/-!
# Cleap.Bridge.M148Tests: the desk's budget is 7 short and 1 short, and what isn't said (step M148)

doc/TASK-LEAN-AFTER-1147.md M148; doc/reports/REPORT-M148.md. The kernel computes every answer here. Inputs are counted from the last one: for the desk of step LU3, 24 is the budget, 25 to 27 are the hours in all of Cyn, Ben and
Ada, and 28 to 31 are the needs from Thursday back to Monday.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable Cleap.Bridge.LU3Client Cleap.Bridge.M148Client Cleap.Bridge.M148Short
open Cleap.Bridge.M23Round (Derivation Line Src Rule Refused Why)
open Cleap.Bridge.AbsRules (Excl)

namespace Cleap.Bridge.M148Tests

local notation "desk!" => desk.negQuery.body
noncomputable abbrev at_ (d : Desk) := Inp.env d.input

/-! ## The desk: 7 short and 1 short -/

def short7 : Desk := { base with needWed := 10 }
def short1 : Desk := { base with budget := 49 }

/-- `t` times this: three times each day's need, Ben's and Cyn's hours in all, and the budget. The last row says `k ≤ 0`. -/
def paid (t k : Int) : Derivation :=
  ⟨[⟨.sum [(3 * t, .row 24), (3 * t, .row 25), (3 * t, .row 26), (3 * t, .row 27), (t, .row 29), (t, .row 30), (t, .row 31)], (List.replicate 12 0, k)⟩], .line 0⟩

/-- **The same inequality is behind both**: `3 · (Mon + Tue + Wed + Thu) ≤ ben + cyn + budget`. No number of today is in it. -/
theorem same : weighted? (at_ short7) desk! (paid 1 7) = .ok (List.replicate 24 0 ++ [-1, -1, -1, 0, 3, 3, 3, 3], 0) ∧
    weighted? (at_ short1) desk! (paid 1 1) = .ok (List.replicate 24 0 ++ [-1, -1, -1, 0, 3, 3, 3, 3], 0) := ⟨rfl, rfl⟩

/-- **It holds for every desk with a plan**, whatever its 32 numbers are. -/
theorem every_desk {ρ : Env _} {v : Val .nat} (hv : Total v) (hd : Derives ρ desk! v) :
    Cleap.Bridge.LeastPoint.dot (List.replicate 24 0 ++ [-1, -1, -1, 0, 3, 3, 3, 3]) (inputs ρ) + 0 ≤ 0 := weighted_holds same.1 hv hd

/-- What is assumed for the budget: Cyn and Ben have no more hours than today, and no day needs less. -/
def others (wed : Int) : List Bound := [⟨25, .atMost, 8⟩, ⟨26, .atMost, 8⟩, ⟨28, .atLeast, 5⟩, ⟨29, .atLeast, wed⟩, ⟨30, .atLeast, 4⟩, ⟨31, .atLeast, 6⟩]

/-- **Seven short, and one short**: at least 59 is needed, and at least 50. -/
theorem budget : explain? (at_ short7) desk! 24 (paid 1 7) = .ok (others 10, ⟨⟨24, .atLeast, 59⟩, 7⟩) ∧
    explain? (at_ short1) desk! 24 (paid 1 1) = .ok (others 7, ⟨⟨24, .atLeast, 50⟩, 1⟩) := ⟨rfl, rfl⟩

/-- **A multiple of the proof gives the same amount.** Its last constant is 14 or 21. -/
theorem rescaled : explain? (at_ short7) desk! 24 (paid 2 14) = .ok (others 10, ⟨⟨24, .atLeast, 59⟩, 7⟩) ∧
    explain? (at_ short7) desk! 24 (paid 3 21) = .ok (others 10, ⟨⟨24, .atLeast, 59⟩, 7⟩) := ⟨rfl, rfl⟩

/-- **In hours**: with the budget as it is, Ben would need 7 hours more in all. Of Wednesday's need 3 hours have to go: each counts three times, and 7 divided by 3 is tightened to 3. -/
theorem hours : explain? (at_ short7) desk! 26 (paid 1 7) =
      .ok ([⟨24, .atMost, 52⟩, ⟨25, .atMost, 8⟩, ⟨28, .atLeast, 5⟩, ⟨29, .atLeast, 10⟩, ⟨30, .atLeast, 4⟩, ⟨31, .atLeast, 6⟩], ⟨⟨26, .atLeast, 15⟩, 7⟩) ∧
    explain? (at_ short7) desk! 29 (paid 1 7) =
      .ok ([⟨24, .atMost, 52⟩, ⟨25, .atMost, 8⟩, ⟨26, .atMost, 8⟩, ⟨28, .atLeast, 5⟩, ⟨30, .atLeast, 4⟩, ⟨31, .atLeast, 6⟩], ⟨⟨29, .atMost, 7⟩, 3⟩) := ⟨rfl, rfl⟩

/-! ## A lower bound, and whether it is enough -/

/-- A result, from private numbers with the outermost first. -/
theorem planned {ρ : Env _} (us : List Nat) (h : (M50Numbers.numberAt? us (M50Numbers.read ρ) desk!).isSome = true) : ∃ v, Total v ∧ Derives ρ desk! v :=
  M50Numbers.anyResult (M50Numbers.reads_read ρ) h

/-- **For the budget it is enough in both cases.** The evidence is a plan: at 59, and at 50. -/
theorem enough : Reached (at_ short7) desk! (others 10) ⟨⟨24, .atLeast, 59⟩, 7⟩ ∧ Reached (at_ short1) desk! (others 7) ⟨⟨24, .atLeast, 50⟩, 1⟩ := by
  constructor
  · obtain ⟨v, hv, hd⟩ := planned (ρ := at_ { short7 with budget := 59 }) [3, 1, 4, 1, 3, 0, 3, 2, 0, 3, 3, 2] rfl
    exact ⟨_, v, hv, hd, of_decide_eq_true rfl, rfl⟩
  · obtain ⟨v, hv, hd⟩ := planned (ρ := at_ { short1 with budget := 50 }) [2, 1, 2, 1, 3, 0, 3, 2, 1, 3, 2, 2] rfl
    exact ⟨_, v, hv, hd, of_decide_eq_true rfl, rfl⟩

/-- Ben's hours by day in the place of his hours in all. -/
def byDay : Derivation :=
  ⟨[⟨.sum [(3, .row 24), (3, .row 25), (3, .row 26), (3, .row 27), (1, .row 9), (1, .row 11), (1, .row 13), (1, .row 15), (1, .row 30), (1, .row 31)], (List.replicate 12 0, 5)⟩], .line 0⟩

/-- **For Ben's hours it isn't.** However many he may work in all, he is free for 10, and there is no plan. So "at least 7 more" is right, and no advice. -/
theorem not_enough (ben : Nat) : Excl (at_ { short7 with ben := ben }) desk! := fun _ hv hd => by
  have h := (explain_ok (show explain? (at_ short7) desk! 24 byDay =
    .ok ([⟨4, .atMost, 4⟩, ⟨5, .atMost, 3⟩, ⟨6, .atMost, 0⟩, ⟨7, .atMost, 3⟩, ⟨25, .atMost, 8⟩, ⟨28, .atLeast, 5⟩, ⟨29, .atLeast, 10⟩, ⟨30, .atLeast, 4⟩, ⟨31, .atLeast, 6⟩], ⟨⟨24, .atLeast, 57⟩, 5⟩) from rfl)).bound
    hv hd (of_decide_eq_true rfl)
  exact absurd h (of_decide_eq_true rfl)

/-- Another proof can give less: here Ben's 10 hours by day are taken, not his 8 in all. The first amount is 7. Neither is claimed to be the largest. -/
theorem weaker : (explain? (at_ short7) desk! 24 byDay).toOption.map (·.2) = some ⟨⟨24, .atLeast, 57⟩, 5⟩ := rfl

/-! ## What isn't said -/

/-- **Several inputs, no amount.** 7 could be hours of Ben's or money, and three hours of need. -/
theorem units : shortfall? (at_ short7) desk! [] (carry desk! (inputs (at_ short7)) (fun _ => true) (paid 1 7)).2 =
    .error (.several [(24, -1), (25, -1), (26, -1), (28, 3), (29, 3), (30, 3), (31, 3)]) := rfl

/-- An input that the evidence doesn't use gets none: Ada's hours in all. -/
theorem not_ada : explain? (at_ short7) desk! 27 (paid 1 7) = .error (.noInput 7) := rfl

/-- **Wrong evidence is refused first**: a wrong constant, a negative multiplier, a row that isn't there. The evidence for 7 is none for the other desk. -/
theorem refused : explain? (at_ short7) desk! 24 (paid 1 8) = .error (.refused (.line 0 (.differs (List.replicate 12 0, 7)))) ∧
    explain? (at_ short7) desk! 24 (paid (-1) (-7)) = .error (.refused (.line 0 (.negative (-3)))) ∧
    explain? (at_ short7) desk! 24 ⟨[], .row 32⟩ = .error (.refused (.last (.noRow 32))) ∧
    explain? (at_ short1) desk! 24 (paid 1 7) = .error (.refused (.line 0 (.differs (List.replicate 12 0, 1)))) := ⟨rfl, rfl, rfl, rfl⟩

/-- The derivation over the open rows for the budget. -/
noncomputable def openBudget : List Bound × Derivation := carry desk! (inputs (at_ short7)) (· == 24) (paid 1 7)

/-- **Today's numbers are looked at again**: with the budget 59 nothing is missing, and where Wednesday needs 7 the assumption isn't true. -/
theorem today : shortfall? (at_ { short7 with budget := 59 }) desk! openBudget.1 openBudget.2 = .error (.kept ⟨24, .atLeast, 59⟩) ∧
    shortfall? (at_ base) desk! openBudget.1 openBudget.2 = .error (.assumed ⟨29, .atLeast, 10⟩) := ⟨rfl, rfl⟩

/-- A private unknown that is left over: Monday's need alone. -/
theorem left : law? desk! [] ⟨[], .row 24⟩ = .error (.unknown 3 (-1)) := rfl

/-! ## Exact integer bound tightening -/

local notation "shifts!" => shifts.negQuery.body
noncomputable abbrev sh (need budget : Nat) := Inp.env (shifts.input need budget)

/-- `7 ≤ 2s`, so `4 ≤ s`, and 5 times that is 20. In fractions 18 is enough: 3½ shifts cost 17½. -/
def four : Derivation := ⟨[⟨.div 2 (.row 0), ([-1], 4)⟩, ⟨.sum [(5, .line 0), (1, .row 1)], ([0], 2)⟩], .line 1⟩

/-- **The budget is 2 short, with the need fixed before the division.** -/
theorem tightened : explain? (sh 7 18) shifts! 0 four = .ok ([⟨1, .atLeast, 7⟩], ⟨⟨0, .atLeast, 20⟩, 2⟩) := rfl

/-- **Without that, nothing is said**: the need isn't divisible by 2 for every number. So there is no weighted inequality, and no amount for the need. -/
theorem withheld : weighted? (sh 7 18) shifts! four = .error (.refused (.line 1 (.remainder 2 1))) ∧
    explain? (sh 7 18) shifts! 1 four = .error (.refused (.line 1 (.remainder 2 1))) := ⟨rfl, rfl⟩

/-- **2 is enough**: four shifts for 20. -/
theorem tight : Reached (sh 7 18) shifts! [⟨1, .atLeast, 7⟩] ⟨⟨0, .atLeast, 20⟩, 2⟩ := by
  obtain ⟨v, hv, hd⟩ := M50Numbers.anyResult (us := [4]) (e := shifts!) (M50Numbers.reads_read (sh 7 20)) rfl
  exact ⟨_, v, hv, hd, of_decide_eq_true rfl, rfl⟩

/-! ## An input that cancels -/

local notation "start!" => start.negQuery.body
noncomputable abbrev st (ready late close : Nat) := Inp.env (start.input ready late close)
def sum : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0], 3)⟩], .line 0⟩

/-- **How late the work ends plays no part, and isn't assumed.** Input 1 is in both guards and in no bound. -/
theorem cancels : weighted? (st 9 2 6) start! sum = .ok ([-1, 0, 1], 0) ∧
    explain? (st 9 2 6) start! 0 sum = .ok ([⟨2, .atLeast, 9⟩], ⟨⟨0, .atLeast, 9⟩, 3⟩) ∧ explain? (st 9 2 6) start! 1 sum = .error (.noInput 3) := ⟨rfl, rfl, rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M148Short.weighted_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms weighted_holds
/-- info: 'Cleap.Bridge.M148Short.explain_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_ok
/-- info: 'Cleap.Bridge.M148Short.claim_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms claim_iff
/-- info: 'Cleap.Bridge.M148Short.open_sol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms open_sol
/-- info: 'Cleap.Bridge.M148Tests.every_desk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms every_desk
/-- info: 'Cleap.Bridge.M148Tests.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms enough
/-- info: 'Cleap.Bridge.M148Tests.not_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_enough
/-- info: 'Cleap.Bridge.M148Tests.tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tight

end Cleap.Bridge.M148Tests
