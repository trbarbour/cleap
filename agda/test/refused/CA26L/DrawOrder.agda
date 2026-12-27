{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26L: with the coin worth 3 first in the guard, the tie comes in the other order.
-- expect: UnequalTerms
-- because: 0 != 3
module CA26L.DrawOrder where

open import Kics.Base
open import Kics.Runtime using (outcome; answers; cut)
open import CA26L.Query using (small-first; large-first; result)

accepted : answers (result small-first 9 3 3 4) ≡ (3 , 1) ∷ (0 , 3) ∷ []
accepted = refl

wrong : answers (result large-first 9 3 3 4) ≡ (3 , 1) ∷ (0 , 3) ∷ []
wrong = refl
