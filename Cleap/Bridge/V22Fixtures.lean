import Cleap.Bridge.E8Rollback
import Cleap.Bridge.V21Fixtures
import Cleap.Bridge.V22Class
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.V22Fixtures: `#logic_nested_class` on `List.zipWith` (step V22.2, H1)

doc/TASK-V22.md W2, H1. In an audited module, as `Cleap.Bridge.V20Fixtures`: the command's
registration check, its injected failures with a retry, its refusals, and what it proves for
`List.zipWith`. The matcher's evidence is `List.zipWith.M1.listCase` (`Cleap.Bridge.V21Fixtures`).
-/

namespace Cleap.Bridge.V22Fixtures

/--
info: rollback: command `Cleap.Bridge.V22Class.elabLogicNestedClass`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V22Class.elabLogicNestedClass in
#logic_nested_class List.zipWith

/--
info: rollback: command `Cleap.Bridge.V22Class.elabLogicNestedClass`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V22Class.elabLogicNestedClass at "decl" in
#logic_nested_class List.zipWith

/--
info: #logic_nested_class List.zipWith: in the class of step V22.2; List.zipWith.nestedObl (the obligation before inlining, H1 and H2), from List.zipWith.nestedStep, List.zipWith.nestedOpsNil and List.zipWith.nestedOpsCons
---
info: registration: command `Cleap.Bridge.V22Class.elabLogicNestedClass`: recorded 4, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded List.zipWith.nestedObl (Cleap.Meta.generatedProofExt)
  recorded List.zipWith.nestedOpsCons (Cleap.Meta.generatedExt)
  recorded List.zipWith.nestedOpsNil (Cleap.Meta.generatedExt)
  recorded List.zipWith.nestedStep (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.V22Class.elabLogicNestedClass in
#logic_nested_class List.zipWith

/--
info: @List.zipWith.nestedObl : ∀ {α β γ : Type} [inst : KicsLean.NonDet α] [inst_1 : KicsLean.NonDet β]
  [inst_2 : KicsLean.NonDet γ],
  V22Zip.ZipObl List.zipWith.L List.zipWith.G List.zipWith.M1.L List.zipWith.nestedOpsNil List.zipWith.nestedOpsCons
    List.zipWith.nestedStep
-/
#guard_msgs in
#check @List.zipWith.nestedObl

/-- info: 'List.zipWith.nestedObl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms List.zipWith.nestedObl

-- the occurrences and the operations, as read
/--
info: def List.zipWith.nestedStep : V22Zip.Step :=
{ nil := V22Zip.Tm.op0 0, cons := V22Zip.Tm.op2 0 (V22Zip.Tm.head 0 1) (V22Zip.Tm.call 2) }
-/
#guard_msgs in
#print List.zipWith.nestedStep

/--
info: def List.zipWith.nestedOpsCons : {α β γ : Type} →
  [KicsLean.NonDet α] → [KicsLean.NonDet β] → [KicsLean.NonDet γ] → α → β → V21Occ.Ops (V22Zip.Two γ) :=
fun {α β γ} [KicsLean.NonDet α] [KicsLean.NonDet β] [KicsLean.NonDet γ] h h' =>
  V21Occ.Ops.ofLists (V22Zip.Two.ofL List.L.fail) [] [] [fun r r_1 => V22Zip.Two.ofL (List.L.cons r.elt r_1.lst)]
-/
#guard_msgs in
#print List.zipWith.nestedOpsCons

-- a unit of another shape is refused, and the refusal leaves nothing
/--
error: #logic_nested_class: `List.filter` is not in the class of step V22.2: the occurrences of `List.filter.G` cannot be read: it isn't a level of the class (six arguments after its types)
-/
#guard_msgs in
#logic_nested_class List.filter

/-- error: Unknown constant `List.filter.nestedStep` -/
#guard_msgs in
#check List.filter.nestedStep

end Cleap.Bridge.V22Fixtures
