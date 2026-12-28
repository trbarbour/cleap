{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q: a hunt is said to find its path with one unit less than it costs.
-- expect: UnequalTerms
-- because: not-ended 0 != a-path 5 0
module CA32Q.OneUnitLess where

open import Kics.Base
open import CA32Q.Controls using (says; two-route; a-path; not-ended)

neighbour : (says 5 97 [] (two-route 1 1) ≡ a-path 5 0) × (says 5 96 [] (two-route 1 1) ≡ not-ended 0)
neighbour = refl , refl

claim : says 5 96 [] (two-route 1 1) ≡ a-path 5 0
claim = refl
