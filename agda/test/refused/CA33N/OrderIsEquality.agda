{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N: "less than" is taken for "the same".
-- expect: UnequalTerms
-- because: true != false
module CA33N.OrderIsEquality where

open import Agda.Builtin.Nat using (_==_ ; _<_)
open import Kics.Base

neighbour : (1 < 1) ≡ (1 == 0)
neighbour = refl

claim : (0 < 1) ≡ (0 == 1)
claim = refl
