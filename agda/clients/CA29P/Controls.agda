{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P, small cases. x + y = 3 with bounds 4 has the slices (3,0) (0,3) and (3,0)
-- (2,1) (1,2) (0,3).
module CA29P.Controls where

open import Kics.Base
open import CA13D.Arithmetic using (_<_)
open import CA24H.Even using (Paid; none; ends; whole; pairs)
open import CA29P.Recognise
open import CA29P.Work

known : (which 3 4 4 [] ≡ just none) × ((which 3 4 4 ((3 , 0) ∷ (0 , 3) ∷ []) ≡ just ends) × (which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) ≡ just whole))
known = refl , refl , refl

-- Forged in the last row, in the first, one row short, and one too many
forged : (which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 4) ∷ []) ≡ nothing) × ((which 3 4 4 ((3 , 1) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) ≡ nothing)
       × ((which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ []) ≡ nothing) × (which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ (0 , 3) ∷ []) ≡ nothing)))
forged = refl , refl , refl , refl

-- The target 0 has one pair, and the right one is `whole`.
at-zero : (which 0 2 2 ((0 , 0) ∷ []) ≡ just whole) × (which 0 2 2 ((0 , 1) ∷ []) ≡ nothing)
at-zero = refl , refl

-- What the comparison with the whole line costs for its own four rows. A target of 1003, with
-- four rows as well, costs the builtin the same and CA27L's `_is_` 200 times as much.
costs : (spent one (pairs 3 4 4) (pairs 3 4 4) ≡ 8) × ((spent calls (pairs 3 4 4) (pairs 3 4 4) ≡ 20)
      × ((spent one (pairs 1003 3 1003) (pairs 1003 3 1003) ≡ 8) × (spent calls (pairs 1003 3 1003) (pairs 1003 3 1003) ≡ 4020)))
costs = refl , refl , refl , refl

-- A test for "at most" isn't a comparison: with it alone the wrong last row passes.
module Loose = With (λ m n → n < suc m)
loose : Loose.which 3 4 4 ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 4) ∷ []) ≡ just whole
loose = refl
