{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA39M.Nine where

open import Kics.Base
open import CA38M.Kind
open import CA39M.Controls using (nine ; ten)

neighbour : kind-of 2 false ten ≡ both 2
neighbour = refl

refused : kind-of 2 false nine ≡ both 2
refused = refl
