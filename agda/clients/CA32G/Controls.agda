{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32G, closed cases with masses written by hand: a hidden name, a position that shows a negation, a name
-- at several positions, weights 0, and a weight that is no product.
module CA32G.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA10C.Polynomials using (*-zero)
open import CA13H.Language using (Val ; Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (start)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; one-of ; two-of)
open import CA27F.Union using (Block ; block ; joint ; names ; tuples)
open import CA29D.Controls using (x-true ; h-true)
open import CA29D.Forest using (Family ; Forest)
open import CA29D.OfBlocks using (union-of)
open import CA29F.Weights using (Table ; whole)
open import CA30D.Controls using (four ; chain₄)
open import CA31G.OfBlocks using (mass)
open import CA32G.Product

-- The first position weighs 2 for `false` and 3 for `true`, the second one 5 and 7.
first-only : Table 1
first-only = tt , (2 , 3)

table : Table 2
table = first-only , (5 , 7)

------------------------------------------------------------------------
-- 1. Two names, one shown. The hidden one is free, but there are two tuples and not four rows to weigh: 2 + 3. A formula over
-- all classes, with the weights 1 and 1 for the hidden one, has each tuple twice.
hidden : (product-mass first-only (one-of []) ≡ 5) × ((mass (weigh 1 first-only) (one-of []) ≡ 5) × (whole 2 (start 2) ((tt , (2 , 3)) , (1 , 1)) ≡ 10))
hidden = refl , (refl , refl)

-- The hidden name is 1 in one block and 0 in the other. It has two names in the joint block, and both blocks show both tuples.
hidden-apart : pair-mass first-only (one-of (h is true ∷ [])) (one-of (h is false ∷ [])) ≡ 5
hidden-apart = refl

------------------------------------------------------------------------
-- 2. Both names shown. All four tuples: 5 times 12. The same bit: 2 * 5 + 3 * 7. Different bits: 2 * 7 + 3 * 5. The first is 1: 3 * 12
related : (product-mass table (two-of []) ≡ 60) × ((product-mass table (two-of (x ≐ h ∷ [])) ≡ 31) × ((product-mass table (two-of (x ≢ h ∷ [])) ≡ 29) × (product-mass table (two-of (x is true ∷ [])) ≡ 36)))
related = refl , (refl , (refl , refl))

-- Pairs: x is 1 and both are the same, so 11 alone. The same and different: nothing
pairs-of : (pair-mass table (two-of (x is true ∷ [])) (two-of (x ≐ h ∷ [])) ≡ 21) × (pair-mass table (two-of (x ≐ h ∷ [])) (two-of (x ≢ h ∷ [])) ≡ 0)
pairs-of = refl , refl

-- One name at three positions: 2 * 5 * 1 + 3 * 7 * 4. As three names: 5 * 12 * 5
three-times three-names : Block 3
three-times = block 1 (((tt , inl tt) , inl tt) , inl tt) []
three-names = block 3 (((tt , inl tt) , inr (inl tt)) , inr (inr (inl tt))) []

repeated : (product-mass (table , (1 , 4)) three-times ≡ 94) × ((product-mass (table , (1 , 4)) three-names ≡ 300) × (pair-mass (table , (1 , 4)) three-times three-names ≡ 94))
repeated = refl , (refl , refl)

------------------------------------------------------------------------
-- 3. Weights 0. A tuple with one still counts as a tuple, and adds nothing.
nothing-for-0 : Table 2
nothing-for-0 = (tt , (0 , 3)) , (5 , 7)

zeros : (product-mass nothing-for-0 (two-of []) ≡ 36) × ((product-mass nothing-for-0 (two-of (x is false ∷ [])) ≡ 0) × (tuples (two-of (x is false ∷ [])) ≡ 2))
zeros = refl , (refl , refl)

-- No position: the empty tuple weighs 1, if there is a row at all.
no-position : (product-mass tt (block 1 tt []) ≡ 1) × (product-mass tt (block 1 tt (inl tt ≢ inl tt ∷ [])) ≡ 0)
no-position = refl , refl

------------------------------------------------------------------------
-- 4. The limits for four blocks that take turns, x is 1 and h is 1. Their union has 01, 10 and 11: 14 + 15 + 21. The upper limit is 36 + 35 + 36 + 35 less 21 for each of three edges.
turns : Family (Block 2) 4
turns = four x-true h-true x-true h-true

in-limits : (lower-limit table chain₄ turns ≡ 50) × ((total (weigh 2 table) (fst (union-of turns)) ≡ 50) × (upper-limit table chain₄ turns ≡ 79))
in-limits = refl , (refl , refl)

------------------------------------------------------------------------
-- 5. THE RESTRICTION. The weight has to be a product over the positions. Two positions are enough for one that isn't: 1 if both bits are the same, else 0.
diagonal : Val 2 → Nat
diagonal ((_ , false) , false) = 1
diagonal ((_ , false) , true)  = 0
diagonal ((_ , true)  , false) = 0
diagonal ((_ , true)  , true)  = 1

private
  one-is-0 : 1 ≡ 0 → ⊥
  one-is-0 ()

  either-0 : (a b : Nat) → a * b ≡ 0 → (a ≡ 0) ⊎ (b ≡ 0)
  either-0 zero    b       e = inl refl
  either-0 (suc a) zero    e = inr refl
  either-0 (suc a) (suc b) ()

no-table : (P : Table 2) → ((v : Val 2) → weigh 2 P v ≡ diagonal v) → ⊥
no-table ((tt , (p , p′)) , (q , q′)) e = by (either-0 (1 * p) q′ (e ((tt , false) , true)))
  where
  by : (1 * p ≡ 0) ⊎ (q′ ≡ 0) → ⊥
  by (inl z) = one-is-0 (trans (sym (e ((tt , false) , false))) (cong (_* q) z))
  by (inr z) = one-is-0 (trans (sym (e ((tt , true) , true))) (trans (cong (1 * p′ *_) z) (*-zero (1 * p′))))
