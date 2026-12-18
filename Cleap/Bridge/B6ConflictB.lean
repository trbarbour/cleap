import Cleap.Bridge.B6ConflictBase

/-! # Cleap.Bridge.B6ConflictB: a hand theorem fills `b6c`'s certification slot, independently. -/

namespace Cleap.Bridge.B6Conflict

@[logic_capability b6c certified]
theorem b6c_cert : Cleap.Bridge.Certified b6c.ctx b6c.L :=
  Cleap.Bridge.Certified.of_good_typed b6c.good b6c.typed

end Cleap.Bridge.B6Conflict
