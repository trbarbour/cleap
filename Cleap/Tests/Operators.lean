import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.Operators: `=:=` and `&>` next to another library's operators (TASK-3i I2)

Here a "library" declares its own global `=:=` and `&>`. Outside logic declarations its
meaning applies untouched; inside a `@[logic]` declaration Cleap's scoped syntax has
priority, so there is no ambiguity. Only the root `CleapTests` imports this module, because
global tokens reach every importer.
-/

namespace Cleap.Tests.Operators

open Cleap.Tests

/-- Another library's `=:=`: heterogeneous equality. -/
infix:50 " =:= " => HEq

/-- Another library's `&>`: a pair. -/
notation:25 a " &> " b => (a, b)

-- Outside logic declarations, the library's meaning.
example : (1 : Nat) =:= (1 : Nat) := HEq.rfl
example : (true &> (2 : Nat)) = (true, 2) := rfl

-- Inside, Cleap's: at `Nat`, which isn't connected, its `=:=` is rejected with Cleap's
-- message rather than an ambiguity.
/-- error: logic: `=:=` at type `Nat` needs a type connected to the runtime (Peano or
two-constant shape, TASK-3i J1) -/
#guard_msgs (error, drop info) in
@[logic] def onNat (a b : Nat) : Nat := a =:= b &> a

-- At a connected type, the logic meaning lifts.
@[logic] def same (a b : N) : N := a =:= b &> a

/-- The lift unifies and guards. -/
example : same.L 0 [] .zero .zero = KicsLean.ensure.L 0
    (KicsLean.unify (Cleap.Supply.site 0 []) N.L.zero N.L.zero) N.L.zero := by
  simp only [same.L, _root_.Bool.L.toRef_ofRef]

-- And outside again, the library's.
example : (N.zero =:= N.zero) := HEq.rfl

end Cleap.Tests.Operators
