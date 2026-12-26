{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: a key that the sum reads is left out of the list. Then the list doesn't
-- cover the sum's numbers, and the bit that this key must have isn't told.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA20F.ForgottenKey where

open import Kics.Base
open import Kics.Runtime using (ID)
open import CA18B.Hints using (bits; items; announce)
open import CA19F.Program using (Point)
open import CA20F.Support
open import CA20F.Enough using (Tells)
open import CA20F.Controls using (wider-at; but-first)

private
  P : Point
  P = wider-at 1 0 1 0

  -- One is paid by the one coin, and its key must be off.
  bit : List (ID × Bool)
  bit = (false ∷ false ∷ [] , false) ∷ []

  told : List ID → Set
  told ks = Tells ks (announce ks (bits (Point.numbers P) (just 1) (items (Point.sum P)))) bit

accepted : told (support P)
accepted = (refl , refl) , tt

wrong : told (but-first (support P))
wrong = (refl , refl) , tt
