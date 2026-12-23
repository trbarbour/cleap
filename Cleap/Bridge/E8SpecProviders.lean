/-!
# Step E8.5: two providers of one class (fixture, T5 of doc/TASK-E8.md)

A general instance and a special one with overlapping heads, as a declared specialisation in a
contract would name them (`Cleap.Std.Contract.Specialisation`). Their data fields differ at the
special head (`op`: 0 against 1), so an exception for them must also name an agreement. A second
pair agrees on every data field. Test only; no contract names them.
-/

namespace Cleap.Bridge.E8Spec

/-- The class both provide. -/
class E8C (α : Type) where
  op : Nat

/-- The general provider. -/
instance general {α : Type} : E8C (List α) := ⟨0⟩

/-- The special provider: the intended one at `List Nat`. Declared later, so resolution prefers it. -/
instance special : E8C (List Nat) := ⟨1⟩

/-- The explicit choice at the use: which provider a client means, stated. -/
@[instance_reducible] def chooseSpecial : E8C (List Nat) := special

/-- A preservation statement about both providers: the special `op` is above the general one. -/
theorem special_op_ge : (general (α := Nat)).op ≤ special.op := by decide

/-- A class whose two providers agree on every data field. -/
class E8D (α : Type) where
  op : Nat

instance generalD {α : Type} : E8D (List α) := ⟨7⟩

instance specialD : E8D (List Nat) := ⟨7⟩

end Cleap.Bridge.E8Spec
