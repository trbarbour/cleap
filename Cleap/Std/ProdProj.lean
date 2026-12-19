import Cleap.Std.ProdCore

/-!
# Cleap.Std.ProdProj: the projection of an unopened pair, as an operand (step P11.0)

doc/TASK-P11.md P11.0, M1; Fable's ruling 1 on P11. A query that constrains a free pair through its
own projection (`atom!(1 ≤ p.1) &> p`) needs the field of the pair **without opening the pair**: the
search opens it at the post (`preparePost`, step S9), and legality reads a projection as an atom
operand (`OpsLegal.proj`, step S10). The lift reads `p.1` and `p.2` in an `atom!` operand as the
owner's structural projections `Prod.L.fstP`, `Prod.L.sndP` (`Cleap.Meta.LiftOwner.projections`).

* A pair hole `i` projects to the hole at the field's ID `.arg k i`: the ID that narrowing and
  `preparePost` give the field. It is `narrow` without the choice at `i`, which, for a type with
  one constructor, carries no information.
* `mk x y` projects to its field; a choice and a guard above the pair are kept above the field.

The projection is an **operand only**: a field hole of an unopened pair is not in any scope, so
`GoodS Γ p → GoodS Γ (fstP p)` is false (Fable's ruling 1). An atom over it is still good, since
a guard's goodness doesn't read the atom's references (`KicsLean.OpsGoodS.hole`).
-/

namespace Prod.L

open KicsLean

variable {α β : Type} [NonDet α] [NonDet β]

/-- **The first projection** of a pair, structural, without opening a pair hole. -/
def fstP : Prod.L α β → α
  | .mk x _ => x
  | .choice i ars alts => NonDet.choice i ars fun k => fstP (alts k)
  | .guard g c x => NonDet.guard g c (fstP x)
  | .fail => NonDet.fail
  | .cut => NonDet.cut
  | .hole i => NonDet.hole (.arg 0 i)

/-- **The second projection** of a pair, structural, without opening a pair hole. -/
def sndP : Prod.L α β → β
  | .mk _ y => y
  | .choice i ars alts => NonDet.choice i ars fun k => sndP (alts k)
  | .guard g c x => NonDet.guard g c (sndP x)
  | .fail => NonDet.fail
  | .cut => NonDet.cut
  | .hole i => NonDet.hole (.arg 1 i)

omit [NonDet β] in
/-- The projection of a pair hole, stated at `NonDet.hole` as the lift writes it: the walks of the
generator rewrite with it before they take the term apart (`Cleap.Meta.projectionLemmas`). -/
@[simp] theorem fstP_hole (i : ID) : fstP (NonDet.hole i : Prod.L α β) = NonDet.hole (.arg 0 i) := rfl
omit [NonDet α] in
@[simp] theorem sndP_hole (i : ID) : sndP (NonDet.hole i : Prod.L α β) = NonDet.hole (.arg 1 i) := rfl
omit [NonDet β] in
@[simp] theorem fstP_mk (x : α) (y : β) : fstP (Prod.L.mk x y) = x := rfl
omit [NonDet α] in
@[simp] theorem sndP_mk (x : α) (y : β) : sndP (Prod.L.mk x y) = y := rfl

end Prod.L
