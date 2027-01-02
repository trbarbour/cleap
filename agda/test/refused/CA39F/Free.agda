{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: nothing != just
module CA39F.Free where

open import Kics.Base
open import CA39F.Select
open import CA39F.Controls using (both ; bit ; two)

neighbour : select two ≡ just (inl tt , (bit false ∷ []) , bit true ∷ [])
neighbour = refl

wrong : select (two , both) ≡ just (inl tt , (both ∷ bit false ∷ []) , bit true ∷ [])
wrong = refl
