import KicsLean.GoodGeneric
theorem CleapLibraryModule.Cleap.Std.HoleSW.runtime : True := trivial

/-!
# Cleap.Std.HoleSW: holes are scoped, generically (step P2.2)

doc/TASK-P2.md O4. The scope predicate of a lifted type (`KicsLean.ScopeShape`) has no rule for
a hole: each type's predicate has its own constructor. The product table (`Cleap.Std.Prod`)
narrows a hole of a pair into two holes of the field types, so it needs that rule for any field
type. `deriving Lifted` gives every connected type an instance (`T.L.instHoleSW`,
`Cleap.Meta.connectGoodness`). It is a class of its own, not a field of `ScopeShape`, so the
runtime's classes stay as they are.
-/

namespace Cleap

open KicsLean

/-- A lifted type whose scope predicate admits a hole at an ID in scope. -/
class HoleSW (L : Type) [NonDet L] [ScopeShape L] : Prop where
  hole_sw : ∀ {Gc : Scope → Constraint → Prop} {Γ : Scope} {i : ID}, InScope Γ i →
    ScopeShape.SW Gc Γ (NonDet.hole i : L)

end Cleap
