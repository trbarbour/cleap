import Cleap.Bridge.P11Query

/-!
# Step B8: a joint source theorem stated through a proposition abbreviation

Codex review of PR 206. Registration compares the stated type with the fixed statement by
definitional equality, so a theorem whose type is a reducible abbreviation of the `SourceLevelA`
statement registers. The command must then recognise it as the joint route too (through reducible
wrappers), not leave soundness and coverage absent.

Also: `Cleap.Meta.PairGen` now imports `Cleap.Bridge.CoverJoint`, the home of the coverage theorem the
route applies (the second finding of the same review).
-/

namespace Cleap.Bridge.B8Abbrev

open KicsLean Cleap.Bridge
open Cleap.Bridge.P11Query

/-- `qa`'s joint source statement, under another name. -/
abbrev QA : Prop := SourceLevelA qa.ctx (source% qa) Faithful.enc qa.L

theorem qa_sourceQ : QA := qa_sourceA

attribute [logic_capability qa source] qa_sourceQ

-- The route's lookup (`jointSource?`, which `#logic_derive_claims` calls first) finds it. The
-- command itself is not run here: it would emit `qa`'s claims a second time, beside `B8Client`'s,
-- in a module no audit job loads.
/-- info: some (Cleap.Bridge.B8Abbrev.qa_sourceQ) -/
#guard_msgs in
run_meta do
  let r ← Lean.Elab.Term.TermElabM.run' (Cleap.Meta.PairGen.jointSource? `Cleap.Bridge.P11Query.qa)
  Lean.logInfo m!"{r}"

end Cleap.Bridge.B8Abbrev
