{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P: the two families have the same singles, pairs and triples. What all four blocks share
-- isn't the same.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA32P.Inferred where

open import Kics.Base
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA32P.Controls using (sums ; fourth)

accepted : sums even-sum ≡ sums odd-sum
accepted = refl

refused : fourth even-sum ≡ fourth odd-sum
refused = refl
