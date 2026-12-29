{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N: a summary for a fuel of 8 is said to be found for one of 9.
-- expect: UnequalTerms
-- because: false != true
module CA33N.OneFuelLess where

open import Kics.Base
open import CA33N.Controls using (looked)

neighbour : looked 9 9 ≡ (true , 0)
neighbour = refl

claim : looked 9 8 ≡ (true , 0)
claim = refl
