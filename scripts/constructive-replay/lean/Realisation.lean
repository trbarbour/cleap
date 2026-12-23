/-!
# What the target version supplies

Compiled by the *target* version. The judge reads this file's export, and accepts nothing else in its place.

**The recursion.** The three declarations of `Init/WF.lean` that see how the stock operator is made, with
the stock types, and with bodies that use no axiom. The replay puts these bodies in the place of the stock
ones.

**Quotients.** Lean 4.38 puts `Quot r` in `Sort (max 1 u)`, so that a quotient is never a proposition. Up
to 4.37 it is in `Sort u`. The newer quotient is defined here from the older one, by boxing the elements.
It has the newer types and the same computation, and `sound` follows from the older axiom.
-/

namespace Realisation

universe u v

variable {α : Sort u} {r : α → α → Prop} {C : α → Sort v}

/-- For `WellFounded.fixF`: recursion on the proof of accessibility. -/
noncomputable def fixF (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) a

/-- For `WellFounded.fixGraph_fixF`. -/
theorem fixGraph_fixF (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (acx : Acc r x) :
    WellFounded.FixGraph F x (fixF F x acx) :=
  Acc.rec (motive := fun x a => WellFounded.FixGraph F x (fixF F x a))
    (fun x _ ih => WellFounded.FixGraph.mk x _ ih) acx

/-- For `WellFounded.fixF_eq`: the recursion equation. -/
theorem fixF_eq (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) (acx : Acc r x) :
    fixF F x acx = F x (fun (y : α) (p : r y x) => fixF F y (Acc.inv acx p)) :=
  Acc.rec (motive := fun x a => fixF F x a = F x (fun y p => fixF F y (Acc.inv a p)))
    (fun _ _ _ => rfl) acx

/-! ## The quotient of Lean 4.38 -/

/-- An element of `α`, in a type that is never a proposition. -/
structure Box (α : Sort u) : Sort (max 1 u) where
  up ::
  down : α

/-- For `Quot`. -/
def Quot {α : Sort u} (r : α → α → Prop) : Sort (max 1 u) :=
  _root_.Quot fun a b : Box α => r a.down b.down

/-- For `Quot.mk`. -/
def Quot.mk {α : Sort u} (r : α → α → Prop) (a : α) : Quot r := _root_.Quot.mk _ (Box.up a)

/-- For `Quot.lift`. -/
def Quot.lift {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
    (h : ∀ a b, r a b → f a = f b) (q : Quot r) : β :=
  _root_.Quot.lift (fun a : Box α => f a.down) (fun a b => h a.down b.down) q

/-- For `Quot.ind`. -/
theorem Quot.ind {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} (h : ∀ a, β (Quot.mk r a))
    (q : Quot r) : β q :=
  _root_.Quot.ind (β := β) (fun a : Box α => h a.down) q

/-- For the axiom `Quot.sound`. -/
theorem Quot.sound {α : Sort u} {r : α → α → Prop} {a b : α} (h : r a b) : Quot.mk r a = Quot.mk r b :=
  _root_.Quot.sound (r := fun a b : Box α => r a.down b.down) h

end Realisation
