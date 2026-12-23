module

public theorem CleapLibraryModule.KicsLean.Instances.runtime : True := trivial
/-!
# KicsLean.Instances: core's instances on numbers and strings, without the axiom of choice (step I17, U4)

`doc/DESIGN.md` L13 keeps `Classical.choice` out of our proofs. Tactics such as `simp` find lemmas about `Int`
and `Nat` by way of these instances, and `==` on names in a checker is one of them. In Lean 4.36.0 the ones that core's search finds first depend on
choice, and so would each proof that meets them. Here each is given again from a core instance or a
decision procedure that doesn't, at high priority, so the search finds this one.

They are propositions, or equal to core's by unfolding, so a term elaborated with one is a term with the
other. On Lean 4.25.0 nothing changes. `Cleap/Tests/BodyUses.lean` checks on the version in use that the
search finds these, and which axioms they have.
-/

public section

namespace KicsLean

/-- The Boolean equality of integers, from their decidable equality. -/
instance (priority := high) instBEqInt : BEq Int := instBEqOfDecidableEq

/-- It decides equality. -/
instance (priority := high) instLawfulBEqInt : LawfulBEq Int where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- The Boolean equality of natural numbers decides equality. -/
instance (priority := high) instLawfulBEqNat : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- The integers are in a linear order. -/
instance (priority := high) instIsLinearOrderInt : Std.IsLinearOrder Int := Int.instIsLinearOrder

/-- So they are in a preorder. -/
instance (priority := high) instIsPreorderInt : Std.IsPreorder Int := Int.instIsLinearOrder.toIsPreorder

/-- The Boolean equality of strings, from their decidable equality. Core's search on 4.36.0 finds one through
the linear order of strings. -/
instance (priority := high) instBEqString : BEq String := @instBEqOfDecidableEq String instDecidableEqString

/-- It decides equality. -/
instance (priority := high) instLawfulBEqString : LawfulBEq String where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

end KicsLean
