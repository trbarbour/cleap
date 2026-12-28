import Cleap.Bridge.LU3Client
import Cleap.Bridge.M148Client
import Cleap.Bridge.M167Seek
import Cleap.Bridge.M7Client

/-!
# Cleap.Bridge.M167Tests: repairs of one chosen input (step M167)

doc/TASK-LEAN-AFTER-1258.md M167; doc/reports/REPORT-M167.md. `m167_repair` runs the search while this file is built, with the command's limits, lets the kernel check the answer, and stops the build if it is another one.
The theorems hold evidence that the search found, or that was written by hand where the text says so. Inputs are counted from the last one: 24 is the desk's budget, 26 are Ben's hours, 29 is Wednesday's need.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable Cleap.Bridge.LU3Client Cleap.Bridge.M148Client Cleap.Bridge.M167Repair
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M157Reached (put)

namespace Cleap.Bridge.M167Tests

local notation "desk!" => desk.negQuery.body
local notation "shifts!" => shifts.negQuery.body
noncomputable abbrev at_ (d : Desk) := Inp.env d.input
noncomputable abbrev sh (need budget : Nat) := Inp.env (shifts.input need budget)

def short7 : Desk := { base with needWed := 10 }
def short1 : Desk := { base with budget := 49 }

/-! ## What the search answers -/

section Command

open Lean Meta Elab Command
open Cleap.Bridge.M167Seek (repair Repair)

/-- `m167_repair e, i, a, b`: the build stops unless `a` is the answer for input `i` upwards and `b` downwards. `none` stands for a result today. -/
-- No other word is reserved, since that would hold in every file that imports this one.
elab "m167_repair " e:term ", " i:num ", " up:term ", " down:term : command => liftTermElabM do
  let a ← NegShow.ask e
  for (side, want) in [(M98Source.Side.atLeast, up), (.atMost, down)] do
    let got : Option Answer ← match (← repair a i.getNat side).2 with
      | .answer x => pure (some x)
      | .today => pure none
      | r => throwError "{repr side}: {repr r}"
    unless ← isDefEq (toExpr got) (← Term.elabTermEnsuringType want (toTypeExpr (Option Answer))) do throwError "{repr side}: {repr got}"

end Command

/-! **Both desks**: the budget has to be 59, or 50. No smaller budget would do, of course. -/
m167_repair short7.plan, 24, some (.exactly 59), some .never
m167_repair short1.plan, 24, some (.exactly 50), some .never
/-! Wednesday's need: 7 hours, or 6. -/
m167_repair short7.plan, 29, some .never, some (.exactly 7)
m167_repair short1.plan, 29, some .never, some (.exactly 6)
/-! **Ben's hours in all: no number helps.** Step M157 could only say "at least 7 more". -/
m167_repair short7.plan, 26, some .never, some .never
/-! Ada's hours aren't in the derivation for today's numbers, and step M157 gave no answer. -/
m167_repair short7.plan, 27, some .never, some .never
/-! The base has a plan today. -/
m167_repair base.plan, 24, none, none

/-! **A budget of 18 for 7 hours: 20 is needed.** Today's contradiction divides the budget's own guard by 5, and step M157 had to withhold this. -/
m167_repair shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩, 0, some (.exactly 20), some .never
m167_repair shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩, 1, some .never, some (.exactly 6)
/-! 9 hours take 25. Step M157 could only say "at least 23". -/
m167_repair shifts.replyAny (Request.any (shifts.input 9 20)) ⟨0, defaultSchedule, 2⟩, 0, some (.exactly 25), some .never
/-! `2a = 2b + 1` has no result for any input. -/
m167_repair M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) ⟨0, defaultSchedule, 2⟩, 0, some .never, some .never

/-- error: Cleap.Bridge.M98Source.Side.atLeast: some (Cleap.Bridge.M167Repair.Answer.exactly 20) -/
#guard_msgs in
m167_repair shifts.replyAny (Request.any (shifts.input 7 18)) ⟨0, defaultSchedule, 2⟩, 0, some (.exactly 19), some .never

/-! ## The budget of 18, step by step -/

/-- The guards with the budget open: `7 ≤ 2 · s` and `5 · s ≤ budget`. **The number 18 isn't in them.** -/
theorem open_rows : oneOpen (sh 7 18) shifts! 0 = (2, [⟨1, [-2, 0], 7⟩, ⟨2, [5, -1], 0⟩]) := rfl

/-- **What the search finds**, about all budgets from 18 to 19: 19 pays for 3 shifts, and they cover 6 hours. Row 2 is `18 ≤ budget`, row 3 is `budget ≤ 19`. -/
def found : Derivation := ⟨[⟨.sum [(1, .row 3), (1, .row 1)], ([5, 0], -19)⟩, ⟨.div 5 (.line 0), ([1, 0], -3)⟩, ⟨.sum [(1, .row 0), (2, .line 1)], ([0, 0], 1)⟩], .line 2⟩
/-- **By hand, as step M157's report has it**: the need's guard is tightened to `4 ≤ s`, and the budget's guard isn't divided. It says `20 ≤ budget`. -/
def byHand : Derivation := ⟨[⟨.div 2 (.row 0), ([-1, 0], 4)⟩, ⟨.sum [(5, .line 0), (1, .row 1), (1, .row 3)], ([0, 0], 1)⟩], .line 1⟩

theorem twenty : answer? (sh 7 18) shifts! 0 .atLeast (.upTo 20 found (some [4])) = .ok (.exactly 20) ∧
    answer? (sh 7 18) shifts! 0 .atLeast (.upTo 20 byHand (some [4])) = .ok (.exactly 20) := ⟨rfl, rfl⟩

/-- What that says. -/
theorem twenty_means : (∃ v, Total v ∧ Derives (put (sh 7 18) 0 20) shifts! v) ∧ ∀ m, 18 ≤ m → (∃ v, Total v ∧ Derives (put (sh 7 18) 0 m) shifts! v) → 20 ≤ m :=
  have h := answer_ok twenty.1
  ⟨h.2.1.2, fun m hm hv => h.2.2 m ⟨hm, hv⟩⟩

/-! ## What is withheld -/

/-- **Without a plan, or with a wrong one, the answer isn't "exactly".** Three shifts cover 6 hours. -/
theorem no_plan : answer? (sh 7 18) shifts! 0 .atLeast (.upTo 20 found none) = .ok (.atLeast 20) ∧
    answer? (sh 7 18) shifts! 0 .atLeast (.upTo 20 found (some [3])) = .ok (.atLeast 20) ∧ answer? (sh 7 18) shifts! 0 .atLeast (.upTo 20 found (some [])) = .ok (.atLeast 20) := ⟨rfl, rfl, rfl⟩

/-- **A number too far is refused**, although there is a plan at it: the evidence doesn't reach up to 21. -/
theorem too_far : answer? (sh 7 18) shifts! 0 .atLeast (.upTo 21 found (some [4])) = .error (.refused (.line 0 (.differs ([5, 0], -20)))) := rfl

/-- Evidence for a range doesn't say "never". It uses a row that isn't there. -/
theorem no_never : (answer? (sh 7 18) shifts! 0 .atLeast (.never found)).toOption = none := rfl

/-- Today's number, a number in the other direction, and an input that doesn't exist. -/
theorem outside : answer? (sh 7 18) shifts! 0 .atLeast (.upTo 18 found (some [4])) = .error .direction ∧
    answer? (sh 7 18) shifts! 0 .atMost (.upTo 20 found (some [4])) = .error .direction ∧ answer? (sh 7 18) shifts! 2 .atLeast (.upTo 20 found (some [4])) = .error .input := ⟨rfl, rfl, rfl⟩

/-- **Today's plan is no repair**: where there is a result today, nothing is accepted, for any evidence. -/
theorem today {f : M167Repair.Found} {a : Answer} {side : M98Source.Side} (h : answer? (sh 7 20) shifts! 0 side f = .ok a) : False :=
  (answer_ok h).today ⟨by cases side <;> exact Nat.le_refl _, M50Numbers.anyResult (M50Numbers.reads_read _) (us := [4]) rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M167Repair.answer_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms answer_ok
/-- info: 'Cleap.Bridge.M167Repair.exactly_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms exactly_unique
/-- info: 'Cleap.Bridge.M167Tests.twenty_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twenty_means
/-- info: 'Cleap.Bridge.M167Tests.today' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms today

end Cleap.Bridge.M167Tests
