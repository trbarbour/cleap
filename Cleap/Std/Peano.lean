import Cleap.Std.Bool
import KicsLean.MonoGeneric

/-!
# Cleap.Std.Peano: the lifted number type (step E3.1)

doc/TASK-E3.md H1: the lifted number type and its instances are library. Until step E3 they were
declared in the test module `Cleap.Tests.Basic`, and every module of the pairing theory imported
the test tree to reach them. Step U1.1 (doc/TASK-U1.md V1) moved the type to this module's
namespace: `Cleap.Std.N`. The old name `Cleap.Tests.N` is an alias for one round, for removal.

* `Cleap.Std.N`: Peano numbers, lifted (`N.L`, with every instance `deriving Lifted` emits).
* `Bool`'s lift comes with it (`Cleap.Std.Bool`): `=:=` on numbers returns `Bool.L`.
* `Cleap.Tests.Milestone.toRef_hom`: the generated `toRef` of `N.L` commutes with the `NonDet`
  constructors (a fact of the lift that the pairing rules use; it mentions no query, H4).
-/

namespace Cleap.Std

/-- Peano numbers, as in the experiments: numbers and literals are out of scope (D9). -/
inductive N where
  | zero
  | succ (n : N)
  deriving DecidableEq, Repr, Lifted

/-- `failed` needs `Nonempty` (TASK-3y Y1). -/
instance : Nonempty N := ⟨.zero⟩

end Cleap.Std

namespace Cleap.Tests

/- **Deprecated alias, for removal after one round** (step U1.1, doc/TASK-U1.md V1): the number
type was `Cleap.Tests.N` until step U1. `open Cleap.Tests (N)` still names `Cleap.Std.N`, with its
constructors and lift (`N.zero`, `N.L`). A qualified `Cleap.Tests.N.L` and `open Cleap.Tests.N` do
not resolve through an alias in Lean 4.25; clients that used them now name `Cleap.Std.N`. -/
export Cleap.Std (N)

end Cleap.Tests

namespace Cleap.Tests.Milestone

/-- The generated `toRef` commutes with the `NonDet` constructors. -/
theorem toRef_hom : KicsLean.NonDetHom Cleap.Std.N.L.toRef :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

end Cleap.Tests.Milestone
