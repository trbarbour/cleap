import Cleap.Std.Bool
import KicsLean.MonoGeneric

/-!
# Cleap.Std.Peano: the lifted number type (step E3.1)

doc/TASK-E3.md H1: the lifted number type and its instances are library. Until step E3 they were
declared in the test module `Cleap.Tests.Basic`, and every module of the pairing theory imported
the test tree to reach them. They keep their names (H3): the number type is still
`Cleap.Tests.N`, whose namespace no longer matches this module's path (REPORT-E3 lists it).

* `Cleap.Tests.N`: Peano numbers, lifted (`N.L`, with every instance `deriving Lifted` emits).
* `Bool`'s lift comes with it (`Cleap.Std.Bool`): `=:=` on numbers returns `Bool.L`.
* `Cleap.Tests.Milestone.toRef_hom`: the generated `toRef` of `N.L` commutes with the `NonDet`
  constructors (a fact of the lift that the pairing rules use; it mentions no query, H4).
-/

namespace Cleap.Tests

/-- Peano numbers, as in the experiments: numbers and literals are out of scope (D9). -/
inductive N where
  | zero
  | succ (n : N)
  deriving DecidableEq, Repr, Lifted

/-- `failed` needs `Nonempty` (TASK-3y Y1). -/
instance : Nonempty N := ⟨.zero⟩

end Cleap.Tests

namespace Cleap.Tests.Milestone

/-- The generated `toRef` commutes with the `NonDet` constructors. -/
theorem toRef_hom : KicsLean.NonDetHom N.L.toRef :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

end Cleap.Tests.Milestone
