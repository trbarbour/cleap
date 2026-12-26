import Cleap.Tests.REP34Producer

/-!
# Cleap.Tests.REP34Made: families that the producer of step REP34 has made, for another module to use

doc/TASK-LEAN-AFTER-625.md, REP34. Each of the first six comes from one line. `Cleap/Tests/REP34Five.lean` imports them.
-/

namespace Cleap.Tests.REP34Made

open Lean Elab Command Cleap.Tests.REP30Tools Cleap.Tests.REP34Producer

/-- The two pairs of steps REP11 to REP30. -/
def outText : String := "(false, false) <|> (true, true)"
def inText : String := "let x := false <|> true; (x, x)"
/-- `outText` with a comment, a line break and more blanks, some of them of two and three bytes a character. -/
def farText : String := "/- é, ∀ -/ (false,\n  false)   <|> (true, true)"
/-- `inText` with a name of two bytes: the same number of characters, and the operator one byte further on. -/
def wideText : String := "let α := false <|> true; (α, α)"
/-- One bit used by both fields, and one more choice in the second. -/
def bothText : String := "let x := false <|> true; (x, x <|> false)"
/-- A choice of pairs, whose second alternative has a choice of its own. -/
def nestText : String := "(false, true) <|> (let p := (true, false <|> true); p)"

run_cmd produceFive `out outText
run_cmd produceFive `ins inText
run_cmd produceFive `far farText
run_cmd produceFive `wide wideText
run_cmd produceFive `both bothText
run_cmd produceFive `nest nestText

/-! ## A record that is attached afterwards -/

/-- Five queries without a record or evidence. -/
def late : Unit := ()
run_cmd do define (← ofExcept ((read (← getEnv) outText).mapError reprStr)).stx `late
/-- Attached afterwards, with the right text. -/
def late.text : String := "(false, false) <|> (true, true)"

/-- **The queries of `outText` and the evidence of `farText`.** All of it passes, the inspector included, and the place
that `forged.place` leads to is wrong for the text that the queries were made from. -/
def forged : Unit := ()
run_cmd do
  let other ← ofExcept ((read (← getEnv) outText).mapError reprStr)
  produceFive `forged farText (declare := fun _ root => define other.stx root)

/-- No record here; `Cleap/Tests/REP34Five.lean` attaches one. -/
def bare : Unit := ()
run_cmd do define (← ofExcept ((read (← getEnv) outText).mapError reprStr)).stx `bare

end Cleap.Tests.REP34Made
