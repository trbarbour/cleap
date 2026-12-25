import Cleap.Tests.REP30Tools

/-!
# Cleap.Tests.REP30Made: families of five queries, honest and not, for another module to inspect (step REP30)

doc/TASK-LEAN-AFTER-588.md, REP30. `Cleap/Tests/REP30Origin.lean` imports this module and says what the inspector of
`Cleap/Tests/REP30Tools.lean` answers. So every lift that it looks at is an imported one.
-/

namespace Cleap.Tests.REP30Made

open Lean Elab Command Cleap.Tests.REP30Tools

/-- The two pairs of steps REP11, REP20 and REP26. -/
def outText : String := "(false, false) <|> (true, true)"
def inText : String := "let x := false <|> true; (x, x)"
/-- `outText` with one more space, so that the operator stands one byte further on. -/
def farText : String := "(false, false)  <|> (true, true)"

/-! ## Made by the producer -/

run_cmd produce `out outText
run_cmd produce `ins inText
run_cmd produce `far farText

/-! ## Not made by the producer

`define` writes the five without a record. -/

/-- Queries of the old text beside a record of the new one, as if the text had been edited and only the record
written again. -/
def stale.text : String := "(false, false) <|> (true, true)"
run_cmd do define (← ofExcept ((read (← getEnv) inText).mapError reprStr)).stx `stale

/-- No record. -/
def bare : Unit := ()
run_cmd do define (← ofExcept ((read (← getEnv) outText).mapError reprStr)).stx `bare

/-- **A record that lies about the place**, beside programs that were written from `outText`. -/
def forged.text : String := "(false, false)  <|> (true, true)"
run_cmd do define (← ofExcept ((read (← getEnv) outText).mapError reprStr)).stx `forged

/-- Written by hand, one by one, with a record written by hand. -/
def byHand.text : String := "(false, false) <|> (true, true)"
@[logic] def byHand.whole : Bool × Bool := (false, false) <|> (true, true)
@[logic] def byHand.first : Bool := match (false, false) <|> (true, true) with | (a, _) => a
@[logic] def byHand.second : Bool := match (false, false) <|> (true, true) with | (_, b) => b
@[logic] def byHand.seen : Bool := match (false, false) <|> (true, true) with | (_, _) => false
@[logic] def byHand.reverse : Bool × Bool := let p := (false, false) <|> (true, true); (p.2, p.1)

/-- Four queries of one text, and no `second`. -/
def lacking.text : String := "let x := false <|> true; (x, x)"
@[logic] def lacking.whole : Bool × Bool := let x := false <|> true; (x, x)
@[logic] def lacking.first : Bool := match (let x := false <|> true; (x, x)) with | (a, _) => a
@[logic] def lacking.seen : Bool := match (let x := false <|> true; (x, x)) with | (_, _) => false
@[logic] def lacking.reverse : Bool × Bool := let p := (let x := false <|> true; (x, x)); (p.2, p.1)

/-- The name `second` stands on another first projection. -/
def doubled.text : String := "let x := false <|> true; (x, x)"
@[logic] def doubled.whole : Bool × Bool := let x := false <|> true; (x, x)
@[logic] def doubled.first : Bool := match (let x := false <|> true; (x, x)) with | (a, _) => a
@[logic] def doubled.second : Bool := match (let x := false <|> true; (x, x)) with | (a, _) => a
@[logic] def doubled.seen : Bool := match (let x := false <|> true; (x, x)) with | (_, _) => false
@[logic] def doubled.reverse : Bool × Bool := let p := (let x := false <|> true; (x, x)); (p.2, p.1)

/-- `seen` is written with a wildcard. -/
def loose.text : String := "let x := false <|> true; (x, x)"
@[logic] def loose.whole : Bool × Bool := let x := false <|> true; (x, x)
@[logic] def loose.first : Bool := match (let x := false <|> true; (x, x)) with | (a, _) => a
@[logic] def loose.second : Bool := match (let x := false <|> true; (x, x)) with | (_, b) => b
set_option linter.unusedVariables false in
@[logic] def loose.seen : Bool := match (let x := false <|> true; (x, x)) with | _ => false
@[logic] def loose.reverse : Bool × Bool := let p := (let x := false <|> true; (x, x)); (p.2, p.1)

/-- `seen` is written for the other pair: `borrowedFive` of step REP26, under the names of one family. -/
def mixed.text : String := "let x := false <|> true; (x, x)"
@[logic] def mixed.whole : Bool × Bool := let x := false <|> true; (x, x)
@[logic] def mixed.first : Bool := match (let x := false <|> true; (x, x)) with | (a, _) => a
@[logic] def mixed.second : Bool := match (let x := false <|> true; (x, x)) with | (_, b) => b
@[logic] def mixed.seen : Bool := match (false, false) <|> (true, true) with | (_, _) => false
@[logic] def mixed.reverse : Bool × Bool := let p := (let x := false <|> true; (x, x)); (p.2, p.1)

section Changed
/-- The operator has its operands the other way round, in this section alone. -/
local macro_rules
  | `(($a, $b)) => `(Prod.mk $b $a)
/-- Lean gives this text another meaning here. -/
def turned.text : String := "(false <|> true, false)"
@[logic] def turned.whole : Bool × Bool := (false <|> true, false)
@[logic] def turned.first : Bool := match (Prod.mk false (false <|> true)) with | .mk a _ => a
@[logic] def turned.second : Bool := match (Prod.mk false (false <|> true)) with | .mk _ b => b
@[logic] def turned.seen : Bool := match (Prod.mk false (false <|> true)) with | .mk _ _ => false
@[logic] def turned.reverse : Bool × Bool := let p := (Prod.mk false (false <|> true)); Prod.mk p.2 p.1

-- And there the producer refuses, and leaves nothing.
/--
error: Cleap.Tests.REP30Tools.Refusal.otherMeaning "the value `true`"
-/
#guard_msgs in
run_cmd produce `turnedToo "(true, false) <|> (true, true)"
run_cmd for r in Role.all do
  if (← getEnv).contains (`Cleap.Tests.REP30Made ++ Family.of `turnedToo r ++ `L) then throwError "left behind"
end Changed

end Cleap.Tests.REP30Made
