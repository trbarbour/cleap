import Cleap.Bridge.B6ViewFacts

/-!
# Cleap.Bridge.B6ViewAfter: the same requests, after the facts are imported (O5 of step B6)

doc/TASK-B6.md, O5. The explicit request for the viewed theorem has the type it had before the
import; the request for the reader's theorem now succeeds; "strongest" says it returned the
reader's.
-/

namespace Cleap.Bridge.B6View

open Cleap.Bridge.B5Tests (oneZeroS oneView)

-- A `def`, so that the request alone fixes the type.
set_option linter.defProp false in
/-- The explicit request for the viewed theorem, after. -/
noncomputable def forAfter := logic_correct_for% oneB6 oneZeroS oneView

-- Its type is unchanged by the import: the same as before, syntactically.
#guard_msgs in
run_meta do
  let b := (← Lean.getConstInfo ``forBefore).type
  let a := (← Lean.getConstInfo ``forAfter).type
  unless a == b do throwError "the type changed under import:{Lean.indentExpr b}\nto{Lean.indentExpr a}"

/-- The reader's theorem, now available. -/
example : Cleap.Bridge.Correct oneB6.ctx Cleap.Bridge.defaultSchedule (source% oneB6)
    Cleap.Bridge.scalarView oneB6.L :=
  logic_correct_reader% oneB6

/--
info: logic_correct% Cleap.Bridge.B6View.oneB6: correctness for the reader's relation (`logic_correct_reader%` asks for it by name), at `Cleap.Bridge.defaultSchedule`
-/
#guard_msgs in
example := logic_correct% oneB6

end Cleap.Bridge.B6View
