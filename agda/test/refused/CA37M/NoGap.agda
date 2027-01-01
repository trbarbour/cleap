{-# OPTIONS --safe --cubical-compatible #-}

-- That a search isn't over doesn't mean that it can be over after the next transition. Here three more are needed.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA37M.NoGap where

open import Kics.Base
open import CA35M.Controls using (yes ; no)
open import CA37M.Places

three-more : can-end 2 (no ∷ no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) 3 ≡ true
three-more = refl

one-more : can-end 2 (no ∷ no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) 1 ≡ true
one-more = refl
