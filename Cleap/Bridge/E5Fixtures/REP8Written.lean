import Cleap.Bridge.REP8Read
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_written_match` (step REP8)

CR1 and CA1 of doc/CHECKS.md for the command of `Cleap.Bridge.REP8Read`. A kernel failure is injected after all its work,
after its first declaration, and between the helper `q.w.reads` and the theorem `q.w` (the checkpoint `"reads"`). Each
leaves nothing, the definitions of the block included, and a retry under the same names adds everything.
-/

namespace Cleap.Bridge.E5Fixtures.REP8Written

/-- info: rollback: command `Cleap.Bridge.REP8Read.elabLogicWrittenMatch`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 75 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP8Read.elabLogicWrittenMatch in
#logic_written_match as w
@[logic] def regM : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end

/-- info: rollback: command `Cleap.Bridge.REP8Read.elabLogicWrittenMatch`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 75 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP8Read.elabLogicWrittenMatch at "decl" in
#logic_written_match as w
@[logic] def regM : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end

/-- info: rollback: command `Cleap.Bridge.REP8Read.elabLogicWrittenMatch`: the injected kernel failure at its checkpoint "reads" left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 75 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Bridge.REP8Read.elabLogicWrittenMatch at "reads" in
#logic_written_match as w
@[logic] def regM : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end

/-! A request that fails late, when the definitions, the text and the helper are there. -/

/--
info: gained:
  declarations: none
  extension entries: none
-/
#guard_msgs (info, drop error) in
#e8_gains in
#logic_written_match as w
@[logic] def regD : Bool := match (true, false) with | (a, _) => a
@[logic] def regR : Bool × Bool := (regD, false <|> true)
#logic_written_match_end

/-! What isn't recorded is an error of the check, so the list of names is dropped: most of it is what `@[logic]` itself
emits. -/

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.REP8Read.elabLogicWrittenMatch in
#logic_written_match as w
@[logic] def regM : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end

open Cleap.Trace in
/-- The text, the helper and the theorem are there. -/
example : regM.written.query.name = "regM" ∧
    (∀ n, Follows (Own.outputs .bit) (regM.L n KicsLean.Supply.root) regM.written.source n) ∧
    ∀ n, Demand.Reads (fun x _ => x) (regM.M1.L n fun a => a) := ⟨rfl, regM.w, regM.w.reads⟩

end Cleap.Bridge.E5Fixtures.REP8Written
