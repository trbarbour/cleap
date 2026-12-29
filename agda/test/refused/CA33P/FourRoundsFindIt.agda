{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P: four rounds are said to pay for every path that there is.
-- expect: UnequalTerms
-- because: not-ended 0 != a-path 14 0
module CA33P.FourRoundsFindIt where

open import Kics.Base
open import CA32Q.Controls using (says; two-route; a-path)
open import CA33P.Controls using (three-route)

neighbour : (says 208 208 [] (two-route 1 1) ≡ a-path 5 111) × (says 446 446 [] (three-route 1 1) ≡ a-path 14 0)
neighbour = refl , refl

claim : says 420 420 [] (three-route 1 1) ≡ a-path 14 0
claim = refl
