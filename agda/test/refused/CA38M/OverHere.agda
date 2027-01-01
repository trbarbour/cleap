{-# OPTIONS --safe --cubical-compatible #-}

-- After two silent transitions with the first limit 0 the search can't be over. After one it can.
-- expect: UnequalTerms
-- because: later 2 != both 2 of type Kind
module CA38M.OverHere where

open import Kics.Base
open import CA35M.Controls using (yes ; no)
open import CA38M.Kind

after-one : kind-of 0 no [] ≡ both 3
after-one = refl

after-two : kind-of 0 no (no ∷ []) ≡ both 2
after-two = refl
