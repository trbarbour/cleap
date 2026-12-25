import Cleap.Bridge.V35Record

/-!
# Cleap.Tests.V35Scope: transparency crossed with hidden names and a local instance (step V35)

doc/TASK-LEAN-AFTER-526.md, V35. Test module. Each scope asks for the whole matrix, so for every case at each of the six
transparencies, and has to give the rows of `V35Record.recorded`. `agrees` checks too that the scope is what it is said
to be, by reads that production no longer makes.
-/

namespace Cleap.Tests.V35Scope

open Cleap.Bridge

#eval V35Record.agrees (names := false) (inst := false)

/-! ## Hidden names

A name is looked up in the current namespace first. These are other things under the names that the statement is about. -/

namespace Hiding
def Cleap.Bridge.V35Unit.honest.G : Nat := 0
def Cleap.Bridge.V35Unit.honest.L : Nat := 0
def Cleap.Bridge.V35Unit.honest.occTerm : Nat := 0
def Cleap.Bridge.V23Rec.Obl : Nat := 0
def List.filter.G : Nat := 0
def Cleap.Supply.site : Nat := 0
def List.L.instNonDet : Nat := 0
end Hiding

-- under these names, another unit's functions: a statement elaborated here would be about `twice`
namespace Exchanging
abbrev Cleap.Bridge.V35Unit.honest.G := @_root_.Cleap.Bridge.V35Unit.twice.G
abbrev Cleap.Bridge.V35Unit.honest.L := @_root_.Cleap.Bridge.V35Unit.twice.L
abbrev Cleap.Bridge.V35Unit.honest.M1.L := @_root_.Cleap.Bridge.V35Unit.twice.M1.L
end Exchanging

namespace Hiding
#eval V35Record.agrees (names := true) (inst := false)
end Hiding

namespace Exchanging
#eval V35Record.agrees (names := true) (inst := false)
end Exchanging

/-! ## An instance of this module, which runs a choice's alternative twice -/

section
attribute [local instance 100000] V35Unit.choosesTwice
#eval V35Record.agrees (names := false) (inst := true)

namespace Hiding
#eval V35Record.agrees (names := true) (inst := true)
end Hiding

namespace Exchanging
#eval V35Record.agrees (names := true) (inst := true)
end Exchanging
end

-- and with every section closed
#eval V35Record.agrees (names := false) (inst := false)

end Cleap.Tests.V35Scope
