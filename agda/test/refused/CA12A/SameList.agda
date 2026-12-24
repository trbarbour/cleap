{-# OPTIONS --safe --cubical-compatible #-}

-- By price, the shallow answer on the right comes before the deep one on the left.
-- expect: UnequalTerms
-- because: 2 != 1
module CA12A.SameList where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA12A.Controls using (deep)

accepted : answers (search 3 [] deep) ≡ 1 ∷ 2 ∷ []
accepted = refl

refused : answers (ranked 3 [] deep) ≡ 1 ∷ 2 ∷ []
refused = refl
