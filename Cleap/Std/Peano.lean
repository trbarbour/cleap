import Cleap.Std.Bool
import KicsLean.MonoGeneric
library_module generator

/-!
# Cleap.Std.Peano: the lifted number type (step E3.1)

doc/TASK-E3.md H1: the lifted number type and its instances are library. Until step E3 they were
declared in the test module `Cleap.Tests.Basic`, and every module of the pairing theory imported
the test tree to reach them. Step U1.1 (doc/TASK-U1.md V1) moved the type to this module's
namespace: `Cleap.Std.N`. The old name `Cleap.Tests.N` was an alias for one round; step E10.5 (doc/TASK-E10.md
A9) removed it.

* `Cleap.Std.N`: Peano numbers, lifted (`N.L`, with every instance `deriving Lifted` emits).
* `Cleap.Std.N.L.NoVar` and the `HoleFree` instance (step E11.1, doc/TASK-E11.md D3): the owner's
  canonical hole-freedom of number terms, which the count gate (`count_gate`) reads; until step E11 a
  test module (`Cleap.Tests.CapsuleCount`) declared it, globally, outside the owner.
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

/-- **Number terms without holes or guards** (step E11.1, D3; the owner adopts the predicate of
`Cleap.Tests.CapsuleCount`). A guard only arises from a binding of a hole, so a computation without
holes has none; excluding guards keeps the check local (`KicsLean.HoleFree`). -/
inductive N.L.NoVar : N.L → Prop
  | zero : N.L.NoVar .zero
  | succ {x : N.L} : N.L.NoVar x → N.L.NoVar (.succ x)
  | choice {i : KicsLean.ID} {ars : List Nat} {alts : Nat → N.L} :
      (∀ j, N.L.NoVar (alts j)) → N.L.NoVar (.choice i ars alts)
  | fail : N.L.NoVar .fail
  | cut : N.L.NoVar .cut

/-- The canonical hole-freedom of number terms. -/
instance N.L.instHoleFree : KicsLean.HoleFree N.L := ⟨N.L.NoVar⟩

/-- **The numbers' law for counts** (step C6.1, doc/TASK-C6.md K1), that of the reference numbers, for
the `Normalize` instance that the derivation made. -/
instance N.L.instOpenSteps : KicsLean.OpenSteps N.L := KicsLean.Transport.openSteps N.L.refMaps

/-- The predicate's law: a hole is not hole-free. -/
theorem N.L.NoVar.not_hole (i : KicsLean.ID) : ¬ N.L.NoVar (.hole i) := nofun

/-- The predicate's law: a guard is not hole-free. -/
theorem N.L.NoVar.not_guard (i : KicsLean.ID) (c : KicsLean.Constraint) (t : N.L) :
    ¬ N.L.NoVar (.guard i c t) := nofun

end Cleap.Std

namespace Cleap.Tests.Milestone

/-- The generated `toRef` commutes with the `NonDet` constructors. -/
theorem toRef_hom : KicsLean.NonDetHom Cleap.Std.N.L.toRef :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

end Cleap.Tests.Milestone
