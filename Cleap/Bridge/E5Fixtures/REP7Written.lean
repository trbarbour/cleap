import Cleap.Bridge.REP7Read
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_written` (step REP7)

CR1 and CA1 of doc/CHECKS.md for the command of `Cleap.Bridge.REP7Read`: an injected kernel failure after its work
that leaves nothing, the definitions of the block included, with a retry; and what it emits against what it records.
-/

namespace Cleap.Bridge.E5Fixtures.REP7Written

/--
info: rollback: command `Cleap.Bridge.REP7Read.elabLogicWritten`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 42 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP7Read.elabLogicWritten in
#logic_written
@[logic] def regP : Bool := false <|> true
@[logic] def regW : Bool × Bool := (regP, regP)
#logic_written_end

/-! What isn't recorded is an error of the check, so the list of names is dropped: most of it is what `@[logic]` itself
emits. The block has no choice, since the check doesn't know a lemma that Lean adds to the lift of one
(`_sparseCasesOn_1.else_eq`), with or without this command (doc/reports/REPORT-REP7.md, section 7). -/

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.REP7Read.elabLogicWritten in
#logic_written
@[logic] def regV : Bool := true
@[logic] def regC : Bool × Bool := let x := regV; (x, x)
#logic_written_end

/-- The definitions and the text are there. -/
example : regC.written.query.name = "regC" ∧ regC.written.defs.map (·.name) = ["regV"] := ⟨rfl, rfl⟩

end Cleap.Bridge.E5Fixtures.REP7Written
