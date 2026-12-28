{-# OPTIONS --safe --cubical-compatible #-}

-- A longer index took the place of identity 0 for all sessions, so 0 has no row. Before that, it has one other reference and three places.
-- expect: UnequalTerms
-- because: nothing != just (1 , 3) of type Maybe (Nat × Nat)
module CA31S.StaleRow where

open import Kics.Base
open import CA29I.Controls using (six)
open import CA30K.Pool using (open-new ; fork ; lookup)
open import CA31S.Controls using (found-behind)

accepted : found-behind 2 5 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ []) 0 ≡ just (1 , 3)
accepted = refl

refused : found-behind 2 5 (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ lookup 1 5 ∷ []) 0 ≡ just (1 , 3)
refused = refl
