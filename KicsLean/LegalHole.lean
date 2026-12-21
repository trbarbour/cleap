import KicsLean.Legal
import KicsLean.SortedSearch
theorem CleapLibraryModule.KicsLean.LegalHole.runtime : True := trivial

/-!
# KicsLean.LegalHole: a hole of a type's type code is legal (step P12.4)

doc/TASK-P12.md P12.4, P12.5; Fable's ruling 1 on P12 (`/mnt/project-files/p12/fable-ruling.md`).
Narrowing a pair hole (`Prod.L.narrow_lg`, in the product owner's `Cleap.Std.ProdLegal`) hands its
continuation the pair of two field holes, at the field positions `.arg 0 i`, `.arg 1 i`. For a
generic field type the owner needs one fact: **a hole in scope with the type's own type code is
legal**. Every legality predicate in the tree already has this rule as a constructor
(`N.L.Legal.hole`, `Bool.L.Legal.hole`, the generated `T.L.Legal.hole` behind `T.L.hole_lg`, and the
pair's `Prod.L.LG.hole`), but `LegalShape` doesn't state it.

A Prop mixin beside `LegalShape`, not a field of it, so that no existing instance changes in this
step; it is a candidate to become a field of `LegalShape` (REPORT-P12). It lives in the runtime, not
in the product owner, because `Connect` (which the owner imports) emits an instance for every
generated type next to `hole_lg`.
-/

namespace KicsLean

/-- **A hole of the type's type code, in scope, is legal** (P12.4). -/
class LegalHole (α : Type) {β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β]
    [LegalShape α] : Prop where
  hole : ∀ {S : TypingCtx} {Γ : Scope} {i : ID}, InScope Γ i →
    typeCodeOf S i = some (TermTyping.typeCode α) → LegalS S Γ (NonDet.hole i : α)

instance instLegalHoleN : LegalHole N.L := ⟨fun hi hc => N.L.Legal.hole hi hc⟩

instance instLegalHoleBool : LegalHole Bool.L := ⟨fun hi hc => Bool.L.Legal.hole hi hc⟩

end KicsLean

/-- info: 'KicsLean.instLegalHoleN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.instLegalHoleN
