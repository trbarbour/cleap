import Cleap.Bridge.SlotB
import Cleap.Bridge.SlotA

/-!
# Cleap.Bridge.SlotBA: two modules that fill one slot, imported B then A (step B5, O4)

doc/TASK-B5.md O4, Y6. Lean merges the imported registrations without a hook that could report, so
the conflict is diagnosed at the first command that reads the slot. The diagnostic lists the
registrations sorted by name: it is the same in `Cleap.Bridge.SlotAB` and `Cleap.Bridge.SlotBA`.
-/

namespace Cleap.Bridge.SlotBA

open Cleap.Bridge.B4Tests

/-- error: logic: the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.SlotA.w5d_certA` (module `Cleap.Bridge.SlotA`), `Cleap.Bridge.SlotB.w5d_certB` (module `Cleap.Bridge.SlotB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
#logic_claims w5d

/-- error: logic: the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.SlotA.w5d_certA` (module `Cleap.Bridge.SlotA`), `Cleap.Bridge.SlotB.w5d_certB` (module `Cleap.Bridge.SlotB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
#logic_record w5d

/-- error: logic: the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.SlotA.w5d_certA` (module `Cleap.Bridge.SlotA`), `Cleap.Bridge.SlotB.w5d_certB` (module `Cleap.Bridge.SlotB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
example := logic_correct% w5d

theorem w5d_certC : Cleap.Bridge.Certified w5d.ctx w5d.L :=
  Cleap.Bridge.Certified.of_good_typed w5d.good w5d.typed

-- A registration into the slot is refused too, even one that names a theorem it replaces.
/-- error: logic: the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.SlotA.w5d_certA` (module `Cleap.Bridge.SlotA`), `Cleap.Bridge.SlotB.w5d_certB` (module `Cleap.Bridge.SlotB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
attribute [logic_capability w5d certified replaces Cleap.Bridge.SlotA.w5d_certA] w5d_certC

-- The capability reports read the slot through the same rule (Codex on PR 158).
/-- error: logic: the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.SlotA.w5d_certA` (module `Cleap.Bridge.SlotA`), `Cleap.Bridge.SlotB.w5d_certB` (module `Cleap.Bridge.SlotB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
#logic_capabilities w5d

/-- error: logic: the slot `certified` of `Cleap.Bridge.B4Tests.w5d` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.SlotA.w5d_certA` (module `Cleap.Bridge.SlotA`), `Cleap.Bridge.SlotB.w5d_certB` (module `Cleap.Bridge.SlotB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md) -/
#guard_msgs in
#logic_outcomes w5d

end Cleap.Bridge.SlotBA
