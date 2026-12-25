{-# OPTIONS --safe --cubical-compatible #-}

-- What a client has isn't a beginning of the depth-first list: at first limit 1 the answer on the right is first.
-- expect: UnequalTerms
-- because: 3 != 1
module CA17A.DepthFirst where

open import Kics.Base
open import Kics.Runtime
open import CA17A.Controls using (split)
open import CA17A.Words using (chunks)

-- Accepted, with first limit 2.
accepted : chunks [] split 2 ((1 , 100) ∷ []) ≡ (1 ∷ []) ∷ []
accepted = refl

refused : chunks [] split 1 ((1 , 100) ∷ []) ≡ (1 ∷ []) ∷ []
refused = refl
