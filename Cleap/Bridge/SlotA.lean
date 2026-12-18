import Cleap.Bridge.B4Tests

/-!
# Cleap.Bridge.SlotA: one of two modules that fill one slot (step B5, O4)

doc/TASK-B5.md O4. `Cleap.Bridge.SlotA` and `Cleap.Bridge.SlotB` each register a proof of
`w5d`'s certification, neither replacing the other. Each module alone is fine; a module that
imports both (`Cleap.Bridge.SlotAB`, `Cleap.Bridge.SlotBA`, in both orders) is told at the first
command that reads the slot.
-/

namespace Cleap.Bridge.SlotA

open Cleap.Bridge.B4Tests

@[logic_capability w5d certified]
theorem w5d_certA : Cleap.Bridge.Certified w5d.ctx w5d.L :=
  Cleap.Bridge.Certified.of_good_typed w5d.good w5d.typed

end Cleap.Bridge.SlotA
