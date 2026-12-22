import Cleap.Bridge.V20G3Class
import Cleap.Bridge.E8Rollback
import Cleap.Tests.RegressCore
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.V20Fixtures: `#logic_g3_class` on `List.filter`, and its refusals (step V20.2)

doc/TASK-V20.md W7, T4, acceptance criterion 2. In an audited module (the declarations it emits
are checked by the audit jobs), so the class's instances for `List.filter` are generated here:

* `#logic_g3_class List.filter` succeeds: the validator accepts `List.filter.G` against its record,
  the record has the class's shape with digits `0`, `1`, `2`, and the equations hold by `rfl`. It
  emits `List.filter.g3Inv`, H3 for `List.filter.L` (no hand-written fact about `List.filter`).
* the registration check: every declaration it emits is recorded (`#registration_check`);
* an injected failure, after its work and after its first declaration, leaves nothing, and a retry
  succeeds (`#e8_rollback`);
* `#logic_g3_class List.zipWith` is refused (its record hands a supply to a parameter's second
  arrow, not to the level: no class shape) and leaves nothing.
-/

namespace Cleap.Bridge.V20Fixtures

/--
info: rollback: command `Cleap.Bridge.V20G3Class.elabLogicG3Class`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 7 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V20G3Class.elabLogicG3Class in
#logic_g3_class List.filter

/--
info: rollback: command `Cleap.Bridge.V20G3Class.elabLogicG3Class`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 7 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.V20G3Class.elabLogicG3Class at "decl" in
#logic_g3_class List.filter

/--
info: #logic_g3_class List.filter: in the class of step V20.2 (digits 0, 1, 2); the contexts read their result 1 and 1 times; List.filter.g3Class, List.filter.g3Inv (V20's invariant), from List.filter.g3Record and List.filter.g3Occs; List.filter.g3Obl (the obligation before inlining), from List.filter.g3Body and List.filter.g3Ops
---
info: registration: command `Cleap.Bridge.V20G3Class.elabLogicG3Class`: recorded 7, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded List.filter.g3Body (Cleap.Meta.generatedExt)
  recorded List.filter.g3Class (Cleap.Meta.generatedProofExt)
  recorded List.filter.g3Inv (Cleap.Meta.generatedProofExt)
  recorded List.filter.g3Obl (Cleap.Meta.generatedProofExt)
  recorded List.filter.g3Occs (Cleap.Meta.generatedExt)
  recorded List.filter.g3Ops (Cleap.Meta.generatedExt)
  recorded List.filter.g3Record (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.V20G3Class.elabLogicG3Class in
#logic_g3_class List.filter

/--
error: #logic_g3_class: `List.zipWith` is not in the class of step V20.2: its record is not one use delegated to a parameter and two to the level, each at a one-digit path
-/
#guard_msgs in
#logic_g3_class List.zipWith

-- the refusal left nothing
/-- error: Unknown constant `List.zipWith.g3Record` -/
#guard_msgs in
#check List.zipWith.g3Record

/--
info: @List.filter.g3Inv : ∀ {α : Type} [inst : KicsLean.NonDet α] (n : Nat) (p : V20Filter.Pred α) (x : List.L α),
  V20Filter.G3Inv List.filter.L 0 1 2 n p x
-/
#guard_msgs in
#check @List.filter.g3Inv

/--
info: @List.filter.g3Obl : ∀ {α : Type} [inst : KicsLean.NonDet α],
  V21Occ.G3Obl List.filter.L List.filter.G List.filter.M1.L List.filter.g3Ops List.filter.g3Body 0 1 2
-/
#guard_msgs in
#check @List.filter.g3Obl

/-- info: 'List.filter.g3Obl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms List.filter.g3Obl

-- the occurrences and the operations, as read
/--
info: def List.filter.g3Body : V21Occ.Body :=
V21Occ.Body.mtch 0 (V21Occ.Body.tail (V21Occ.Ctx.call 1)) (V21Occ.Body.tail (V21Occ.Ctx.op1 0 (V21Occ.Ctx.call 2)))
-/
#guard_msgs in
#print List.filter.g3Body

/--
info: def List.filter.g3Ops : {α : Type} → [KicsLean.NonDet α] → α → V21Occ.Ops (List.L α) :=
fun {α} [KicsLean.NonDet α] h => V21Occ.Ops.ofLists List.L.fail [] [fun r => List.L.cons h r] []
-/
#guard_msgs in
#print List.filter.g3Ops

/-- info: 'List.filter.g3Inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms List.filter.g3Inv

end Cleap.Bridge.V20Fixtures
