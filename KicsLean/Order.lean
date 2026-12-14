import KicsLean.Core

/-!
# KicsLean.Order: the approximation order `⊑`

`t ⊑ t'`: `t'` is `t` with some `cut`s replaced by more tree (doc/DESIGN.md, Meaning).
`cut` is below everything; the order is congruent on constructors and pointwise on
suspended children, and a `choice` keeps its ID and arities.

Moved here from `Proofs.lean` in step 2b, because the search needs the order to state
which programs may stop early (`Refining`, C5).
-/

namespace KicsLean

/-- A lifted type with its approximation order. -/
class ApproxOrder (α : Type) where
  /-- `le t t'`: `t'` refines `t`. -/
  le : α → α → Prop

/-- The approximation order on `N.L`. -/
inductive N.L.Approx : N.L → N.L → Prop
  | cut (t : N.L) : N.L.Approx .cut t
  | zero : N.L.Approx .zero .zero
  | succ {a b : N.L} : N.L.Approx a b → N.L.Approx (.succ a) (.succ b)
  | choice {i : ID} {ar : Arities} {l l' r r' : Susp N.L} :
      (∀ u, N.L.Approx (l u) (l' u)) → (∀ u, N.L.Approx (r u) (r' u)) →
      N.L.Approx (.choice i ar l r) (.choice i ar l' r')
  | fail : N.L.Approx .fail .fail
  | hole (i : ID) : N.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : N.L} :
      N.L.Approx x x' → N.L.Approx (.guard g c x) (.guard g c x')

/-- The approximation order on `Bool.L`. -/
inductive Bool.L.Approx : Bool.L → Bool.L → Prop
  | cut (t : Bool.L) : Bool.L.Approx .cut t
  | false : Bool.L.Approx .false .false
  | true : Bool.L.Approx .true .true
  | choice {i : ID} {ar : Arities} {l l' r r' : Susp Bool.L} :
      (∀ u, Bool.L.Approx (l u) (l' u)) → (∀ u, Bool.L.Approx (r u) (r' u)) →
      Bool.L.Approx (.choice i ar l r) (.choice i ar l' r')
  | fail : Bool.L.Approx .fail .fail
  | hole (i : ID) : Bool.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : Bool.L} :
      Bool.L.Approx x x' → Bool.L.Approx (.guard g c x) (.guard g c x')

/-- The approximation order on `List.L α`, given the order on the elements. -/
inductive List.L.Approx {α : Type} [ApproxOrder α] : List.L α → List.L α → Prop
  | cut (t : List.L α) : List.L.Approx .cut t
  | nil : List.L.Approx .nil .nil
  | cons {h h' : α} {t t' : List.L α} :
      ApproxOrder.le h h' → List.L.Approx t t' → List.L.Approx (.cons h t) (.cons h' t')
  | choice {i : ID} {ar : Arities} {l l' r r' : Susp (List.L α)} :
      (∀ u, List.L.Approx (l u) (l' u)) → (∀ u, List.L.Approx (r u) (r' u)) →
      List.L.Approx (.choice i ar l r) (.choice i ar l' r')
  | fail : List.L.Approx .fail .fail
  | hole (i : ID) : List.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : List.L α} :
      List.L.Approx x x' → List.L.Approx (.guard g c x) (.guard g c x')

/-- The approximation order on `Pair.L α β`. -/
inductive Pair.L.Approx {α β : Type} [ApproxOrder α] [ApproxOrder β] :
    Pair.L α β → Pair.L α β → Prop
  | cut (t : Pair.L α β) : Pair.L.Approx .cut t
  | mk {a a' : α} {b b' : β} :
      ApproxOrder.le a a' → ApproxOrder.le b b' → Pair.L.Approx (.mk a b) (.mk a' b')
  | choice {i : ID} {ar : Arities} {l l' r r' : Susp (Pair.L α β)} :
      (∀ u, Pair.L.Approx (l u) (l' u)) → (∀ u, Pair.L.Approx (r u) (r' u)) →
      Pair.L.Approx (.choice i ar l r) (.choice i ar l' r')
  | fail : Pair.L.Approx .fail .fail
  | hole (i : ID) : Pair.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : Pair.L α β} :
      Pair.L.Approx x x' → Pair.L.Approx (.guard g c x) (.guard g c x')

instance : ApproxOrder N.L := ⟨N.L.Approx⟩
instance : ApproxOrder Bool.L := ⟨Bool.L.Approx⟩
instance {α : Type} [ApproxOrder α] : ApproxOrder (List.L α) := ⟨List.L.Approx⟩
instance {α β : Type} [ApproxOrder α] [ApproxOrder β] : ApproxOrder (Pair.L α β) :=
  ⟨Pair.L.Approx⟩

@[inherit_doc] infix:50 " ⊑ " => N.L.Approx
@[inherit_doc] infix:50 " ⊑ᵇ " => Bool.L.Approx

/-- Reflexivity of the order, per type. -/
class ApproxRefl (α : Type) [ApproxOrder α] : Prop where
  refl : ∀ t : α, ApproxOrder.le t t

namespace N.L

@[refl] theorem Approx.refl : ∀ t : N.L, t ⊑ t
  | .zero => .zero
  | .succ a => .succ (Approx.refl a)
  | .choice _ _ l r => .choice (fun u => Approx.refl (l u)) (fun u => Approx.refl (r u))
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (Approx.refl x)
  | .cut => .cut _

theorem Approx.trans {a b c : N.L} (h₁ : a ⊑ b) (h₂ : b ⊑ c) : a ⊑ c := by
  induction h₁ generalizing c with
  | cut => exact .cut _
  | zero => exact h₂
  | succ _ ih => cases h₂ with | succ h => exact .succ (ih h)
  | choice _ _ ihl ihr =>
    cases h₂ with | choice hl hr => exact .choice (fun u => ihl u (hl u)) (fun u => ihr u (hr u))
  | fail => exact h₂
  | hole => exact h₂
  | guard _ ih => cases h₂ with | guard h => exact .guard (ih h)

end N.L

namespace Bool.L

@[refl] theorem Approx.refl : ∀ t : Bool.L, t ⊑ᵇ t
  | .false => .false
  | .true => .true
  | .choice _ _ l r => .choice (fun u => Approx.refl (l u)) (fun u => Approx.refl (r u))
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (Approx.refl x)
  | .cut => .cut _

end Bool.L

instance : ApproxRefl N.L := ⟨N.L.Approx.refl⟩
instance : ApproxRefl Bool.L := ⟨Bool.L.Approx.refl⟩

theorem List.L.Approx.refl {α : Type} [ApproxOrder α] [ApproxRefl α] :
    ∀ t : List.L α, List.L.Approx t t
  | .nil => .nil
  | .cons h t => .cons (ApproxRefl.refl h) (List.L.Approx.refl t)
  | .choice _ _ l r => .choice (fun u => List.L.Approx.refl (l u)) (fun u => List.L.Approx.refl (r u))
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (List.L.Approx.refl x)
  | .cut => .cut _

theorem Pair.L.Approx.refl {α β : Type} [ApproxOrder α] [ApproxOrder β] [ApproxRefl α]
    [ApproxRefl β] : ∀ t : Pair.L α β, Pair.L.Approx t t
  | .mk a b => .mk (ApproxRefl.refl a) (ApproxRefl.refl b)
  | .choice _ _ l r => .choice (fun u => Pair.L.Approx.refl (l u)) (fun u => Pair.L.Approx.refl (r u))
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (Pair.L.Approx.refl x)
  | .cut => .cut _

instance {α : Type} [ApproxOrder α] [ApproxRefl α] : ApproxRefl (List.L α) :=
  ⟨List.L.Approx.refl⟩
instance {α β : Type} [ApproxOrder α] [ApproxOrder β] [ApproxRefl α] [ApproxRefl β] :
    ApproxRefl (Pair.L α β) := ⟨Pair.L.Approx.refl⟩

end KicsLean
