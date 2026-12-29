{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E, closed cases with numbers written by hand: an image with a hidden name, a union that isn't
-- closed, four sets that aren't blocks, and the two families that pairs and triples can't tell apart.
module CA34E.Controls where

open import Kics.Base
open import CA13H.Store using (not)
open import CA13H.Language using (Val ; Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA27F.Exact using (Shows)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (highest ; from-to)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA33E.Controls using (each-three ; forced-one)
open import CA33E.Interval
open import CA33E.Tight using (counted)
open import CA34E.Closed
open import CA34E.Right

private
  row : Bool → Bool → Val 2
  row a b = (tt , a) , b

------------------------------------------------------------------------
-- 1. One block with a hidden name h, and a ≢ h, h ≢ b for the shown a and b. So a and b are equal.

private
  hidden : Block 2
  hidden = block 3 ((tt , inr (inr (inl tt))) , inl tt) ((inr (inr (inl tt)) ≢ inr (inl tt)) ∷ (inr (inl tt) ≢ inl tt) ∷ [])

  zeros ones : Val 3
  zeros = ((tt , false) , true) , false
  ones  = ((tt , true) , false) , true

  shows-zeros : Shows hidden (row false false)
  shows-zeros = zeros , ((λ ()) , (λ ()) , tt) , refl
  shows-ones : Shows hidden (row true true)
  shows-ones = ones , ((λ ()) , (λ ()) , tt) , refl

-- The fourth tuple, and the value that was found for h
with-hidden : (third 2 (row false false) (row false false) (row true true) ≡ row true true)
            × (fst (block-closed hidden _ _ _ shows-zeros shows-zeros shows-ones) ≡ ones)
with-hidden = refl , refl

------------------------------------------------------------------------
-- 2. The union of two blocks. One says that a is 0 and the other that b is 0. Three tuples are shown, and
-- the fourth one isn't.

private
  a₀ b₀ : Block 2
  a₀ = block 2 ((tt , inr (inl tt)) , inl tt) (inr (inl tt) is false ∷ [])
  b₀ = block 2 ((tt , inr (inl tt)) , inl tt) (inl tt is false ∷ [])

  Either : Val 2 → Set
  Either v = Shows a₀ v ⊎ Shows b₀ v

union-not-closed : Closed (third 2) Either → ⊥
union-not-closed h = no (h (row false false) (row false true) (row true false) (inl (row false false , (refl , tt) , refl)) (inl (row false true , (refl , tt) , refl)) (inr (row true false , (refl , tt) , refl)))
  where
  no : Either (row true true) → ⊥
  no (inl (((_ , true)  , _) , (() , _) , _))
  no (inl (((_ , false) , _) , _ , ()))
  no (inr ((_ , true)  , (() , _) , _))
  no (inr ((_ , false) , _ , ()))

------------------------------------------------------------------------
-- 3. CA33E's four sets that force 0 with no empty triple, as sets of rows of two bits: each lacks one row.

Rows : Set
Rows = Val 2 → Bool

private
  _and_ : Bool → Bool → Bool
  true  and b = b
  false and _ = false

  -- All rows but this one. `plus` is true for different bits.
  lacks : Bool → Bool → Rows
  lacks a b ((_ , a′) , b′) = not (not (plus a a′) and not (plus b b′))

  how-many : Rows → Nat
  how-many s = one (s (row false false)) + (one (s (row false true)) + (one (s (row true false)) + one (s (row true true))))
    where
    one : Bool → Nat
    one true  = 1
    one false = 0

  _∩_ : Rows → Rows → Rows
  (s ∩ t) v = s v and t v

  s₁ s₂ s₃ s₄ : Rows
  s₁ = lacks true true
  s₂ = lacks true false
  s₃ = lacks false true
  s₄ = lacks false false

four-sets : Proper
four-sets = record
  { w = how-many s₁ ; x = how-many s₂ ; y = how-many s₃ ; z = how-many s₄
  ; wx = how-many (s₁ ∩ s₂) ; wy = how-many (s₁ ∩ s₃) ; wz = how-many (s₁ ∩ s₄) ; xy = how-many (s₂ ∩ s₃) ; xz = how-many (s₂ ∩ s₄) ; yz = how-many (s₃ ∩ s₄)
  ; wxy = how-many ((s₁ ∩ s₂) ∩ s₃) ; wxz = how-many ((s₁ ∩ s₂) ∩ s₄) ; wyz = how-many ((s₁ ∩ s₃) ∩ s₄) ; xyz = how-many ((s₂ ∩ s₃) ∩ s₄) }

-- They have these numbers, the interval says 0 where each triple has 1, and they aren't closed.
open-sets : (four-sets ≡ counted each-three) × ((highest (four-limits four-sets) ≡ 0) × (Blocks.smallest-triple {0} four-sets ≡ 1))
open-sets = refl , refl , refl

not-closed : Closed (third 2) (λ v → s₁ v ≡ true) → ⊥
not-closed h = no (h (row false false) (row false true) (row true false) refl refl refl)
  where
  no : s₁ (row true true) ≡ true → ⊥
  no ()

-- So no four blocks have these numbers, whatever they show.
not-of-blocks : {j : Nat} (as : Family (Block j) 4) → numbers-of as ≡ counted each-three → ⊥
not-of-blocks as = no-such-blocks as (counted each-three) refl tt

------------------------------------------------------------------------
-- 4. The parity families: 1 and 0 tuples in all four, and the same interval 0 to 1. The ends are the smallest
-- triple, and the 0 of the second family stays possible: the bound on a block's own tuples just holds.

private
  in-all : Family (Block 3) 4 → Nat
  in-all ((((_ , a) , b) , c) , e) = tuples (joint (joint (joint a b) c) e)

parity : ((in-all even-sum ≡ 1) × (in-all odd-sum ≡ 0)) × ((numbers-of even-sum ≡ numbers-of odd-sum) × (four-limits (numbers-of odd-sum) ≡ from-to 0 1))
parity = (refl , refl) , refl , refl

just-holds : let open Proper (numbers-of odd-sum) in ((wx + (wy + wz)) + wxy ≡ 7) × (w + (wxy + (wxz + wyz)) ≡ 7)
just-holds = refl , refl

-- A family where one triple is the four together. The bound for a block's own tuples isn't used here.
one-triple : (in-all forced-one ≡ 1) × ((Proper.wxy (numbers-of forced-one) ≡ 1) × (four-limits (numbers-of forced-one) ≡ from-to 1 1))
one-triple = refl , refl , refl

-- Without an element in the two other triples the bound is false: the same block three times, and one that
-- has nothing in common with it.
three-alike : Family (Block 2) 4
three-alike = (((tt , a₀) , a₀) , a₀) , block 2 ((tt , inr (inl tt)) , inl tt) (inr (inl tt) is true ∷ [])

needs-both : let open Proper (numbers-of three-alike) in ((wx + (wy + wz)) + wxy ≡ 6) × ((w + (wxy + (wxz + wyz)) ≡ 4) × (highest (four-limits (numbers-of three-alike)) ≡ 0))
needs-both = refl , refl , refl
