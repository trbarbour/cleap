import Cleap.Bridge.V21Matcher
import Cleap.Bridge.E8Rollback
import Cleap.Tests.RegressCore
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.V21Fixtures: `#logic_matcher_class` on `List.zipWith`'s matcher (step V21.4)

doc/TASK-V21.md W8, H4. In an audited module, as `Cleap.Bridge.V20Fixtures`: the command's
registration check, its injected failures with a retry, and its refusals. The obligation of
`List.filter` (H1, H2) is emitted by `#logic_g3_class` in `Cleap.Bridge.V20Fixtures`.
-/

namespace Cleap.Bridge.V21Fixtures

/--
info: rollback: command `Cleap.Bridge.V21Matcher.elabLogicMatcherClass`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V21Matcher.elabLogicMatcherClass in
#logic_matcher_class List.zipWith.M1

/--
info: rollback: command `Cleap.Bridge.V21Matcher.elabLogicMatcherClass`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 1 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V21Matcher.elabLogicMatcherClass at "decl" in
#logic_matcher_class List.zipWith.M1

/--
info: #logic_matcher_class List.zipWith.M1: a matcher on a list; List.zipWith.M1.listCase (H4 of step V21)
---
info: registration: command `Cleap.Bridge.V21Matcher.elabLogicMatcherClass`: recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded List.zipWith.M1.listCase (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.V21Matcher.elabLogicMatcherClass in
#logic_matcher_class List.zipWith.M1

/--
info: @List.zipWith.M1.listCase : ∀ {β γ : Type} [inst : KicsLean.NonDet β] [inst_1 : KicsLean.NonDet γ],
  V21ListCase.ListCase List.zipWith.M1.L
-/
#guard_msgs in
#check @List.zipWith.M1.listCase

/-- info: 'List.zipWith.M1.listCase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms List.zipWith.M1.listCase

-- a matcher on another type is refused, and the refusal leaves nothing
/--
error: #logic_matcher_class: `List.filter.M1` is not a matcher on a list: its levels are not a fuel, a continuation for `nil`, one for `cons` that takes the head and the tail, and a list
-/
#guard_msgs in
#logic_matcher_class List.filter.M1

/-- error: Unknown constant `List.filter.M1.listCase` -/
#guard_msgs in
#check List.filter.M1.listCase

end Cleap.Bridge.V21Fixtures
