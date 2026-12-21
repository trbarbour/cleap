import Cleap.Std.Add
import Cleap.Std.Ground

/-!
# Cleap.Bridge.E12OpenAdd: naming addition in a logic body (step E12.3, T5)

doc/TASK-E12.md F5. A logic definition has no plain constant at its name, so a selective open of it
can't work; the message says what to write: `Cleap.Std.add`, or `open Cleap.Std`. A selective open
that Lean accepts is unchanged, and an unknown name that is not a logic definition keeps Lean's own
message (the hint elaborator, `Cleap.Meta.elabOpenLogicHint`, takes only the failing case).
-/

open Cleap.Std (N)

namespace Cleap.Bridge.E12OpenAdd

/-! ## The refused selective open, and what to write -/

/--
error: logic: `Cleap.Std.add` is a logic definition, which declares no plain constant at its name (only `Cleap.Std.add.L`, its group and its skeleton), so `open Cleap.Std (add)` can't name it. In a logic body write `Cleap.Std.add`, or open the whole namespace with `open Cleap.Std` (step E12.3)
-/
#guard_msgs in
open Cleap.Std (add)

-- Before a logic body, with `in`: the open is refused, so the body doesn't see `add`.
/--
error: logic: `Cleap.Std.add` is a logic definition, which declares no plain constant at its name (only `Cleap.Std.add.L`, its group and its skeleton), so `open Cleap.Std (add)` can't name it. In a logic body write `Cleap.Std.add`, or open the whole namespace with `open Cleap.Std` (step E12.3)
---
error: Unknown identifier `add`
-/
#guard_msgs in
open Cleap.Std (add) in
@[logic] def twice (x : N) : N := add x x

-- What the message says to write: the qualified name ...
@[logic] def twiceQ (x : N) : N := Cleap.Std.add x x

-- ... or the whole namespace.
section
open Cleap.Std
@[logic] def twiceO (x : N) : N := add x x
end

/-! ## Unchanged: an accepted selective open, an unknown name -/

section
open Cleap.Std (N)
open KicsLean (num)
example : num 0 = .app 0 [] := rfl
end

/-- error: Unknown constant `Cleap.Std.noSuchName` -/
#guard_msgs in
open Cleap.Std (noSuchName)

end Cleap.Bridge.E12OpenAdd
