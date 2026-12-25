{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15A, other orders. A solver may number the bits in another order than they are
-- drawn, if the matching of the two orders is given. It then has the same occurrences,
-- by an explicit correspondence of positions, but in general not the same list.
module CA15A.Reorder where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Project using (size)
open import CA14C.Contract using (same-size)
open import CA15A.Solve using (by-store; rows-exact)

private variable
  A : Set

-- `drawn` turns a row in the solver's order into the row as it is drawn. `name` says
-- which bit of the solver's row a drawn bit is.
record Matching (n : Nat) : Set where
  field
    drawn : Bits n ≅ Bits n
    name  : Var n → Var n
    looks : (β : Bits n) (x : Var n) → look n (to drawn β) x ≡ look n β (name x)

module _ {n : Nat} (M : Matching n) where
  open Matching M

  term : Term n → Term n
  term (bit b) = bit b
  term (var x) = var (name x)

  atom : Atom n → Atom n
  atom (s ≐ t) = term s ≐ term t
  atom (s ≠ t) = term s ≠ term t

  renamed : Guards n → Guards n
  renamed []       = []
  renamed (g ∷ gs) = atom g ∷ renamed gs

  private
    values : (β : Bits n) (t : Term n) → value n (to drawn β) t ≡ value n β (term t)
    values β (bit b) = refl
    values β (var x) = looks β x

    ends : {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → a ≡ b → a′ ≡ b′
    ends refl refl e = e

    there : (β : Bits n) (g : Atom n) → Holds n β (atom g) → Holds n (to drawn β) g
    there β (s ≐ t) = ends (sym (values β s)) (sym (values β t))
    there β (s ≠ t) = ends (sym (values β s)) (cong flip (sym (values β t)))
    again : (β : Bits n) (g : Atom n) → Holds n (to drawn β) g → Holds n β (atom g)
    again β (s ≐ t) = ends (values β s) (values β t)
    again β (s ≠ t) = ends (values β s) (cong flip (values β t))

    there-all : (β : Bits n) (gs : Guards n) → Sat n β (renamed gs) → Sat n (to drawn β) gs
    there-all β []       _       = tt
    there-all β (g ∷ gs) (h , s) = there β g h , there-all β gs s
    again-all : (β : Bits n) (gs : Guards n) → Sat n (to drawn β) gs → Sat n β (renamed gs)
    again-all β []       _       = tt
    again-all β (g ∷ gs) (h , s) = again β g h , again-all β gs s

  renamed-sat : (β : Bits n) (gs : Guards n) → Sat n β (renamed gs) ≅ Sat n (to drawn β) gs
  renamed-sat β gs = iso (there-all β gs) (again-all β gs) (λ s → Sat-unique n β (renamed gs) _ s) (λ s → Sat-unique n (to drawn β) gs _ s)

  -- Solve in the solver's order, and put every row back in the order of the draws.
  through : Guards n → List (Bits n)
  through gs = map (to drawn) (by-store n (renamed gs))

  through-exact : (gs : Guards n) (β : Bits n) → β ∈ through gs ≅ Sat n β gs
  through-exact gs β = map-in (to drawn) (by-store n (renamed gs)) β ∘≅
    Σ≅ (λ γ → ×≅ (rows-exact n (renamed gs) γ ∘≅ renamed-sat γ gs) (moved γ)) ∘≅ iso
    (λ { (.(from drawn β) , s , refl) → subst (λ γ → Sat n γ gs) (to-from drawn β) s })
    (λ s → from drawn β , subst (λ γ → Sat n γ gs) (sym (to-from drawn β)) s , refl)
    (λ { (.(from drawn β) , s , refl) → cong (λ s → from drawn β , s , refl) (Sat-unique n _ gs _ s) })
    (λ s → Sat-unique n β gs _ s)
    where
    moved : (γ : Bits n) → (to drawn γ ≡ β) ≅ (from drawn β ≡ γ)
    moved γ = iso (λ e → trans (cong (from drawn) (sym e)) (from-to drawn γ)) (λ e → trans (cong (to drawn) (sym e)) (to-from drawn β))
      (λ e → unique (bits≟ n) _ e) (λ e → unique (bits≟ n) _ e)

  -- The permutation between the two lists, position by position
  permutation : (gs : Guards n) (β : Bits n) → β ∈ through gs ≅ β ∈ by-store n gs
  permutation gs β = through-exact gs β ∘≅ iso (from (rows-exact n gs β)) (to (rows-exact n gs β)) (to-from (rows-exact n gs β)) (from-to (rows-exact n gs β))

  -- So a client that only counts occurrences may use any order.
  same-occurrences : (gs : Guards n) (g : Bits n → A) (v : A) → v ∈ map g (through gs) ≅ v ∈ map g (by-store n gs)
  same-occurrences gs g v = map-in g (through gs) v ∘≅ Σ≅ (λ β → ×≅ (permutation gs β) id≅) ∘≅
    iso (from there′) (to there′) (to-from there′) (from-to there′)
    where
    there′ = map-in g (by-store n gs) v

  same-length : (gs : Guards n) → size (through gs) ≡ size (by-store n gs)
  same-length gs = same-size (through gs) (by-store n gs) λ {β} → permutation gs β
