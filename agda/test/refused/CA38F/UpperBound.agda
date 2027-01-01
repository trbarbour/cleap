{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38F: the excess is taken for an upper bound of what the members share. It is 1, and they share 2.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA38F.UpperBound where

open import Kics.Base
open import CA13D.Arithmetic using (smaller)
open import CA38F.Strict using (excess ; in-all)

neighbour : smaller excess in-all ≡ excess
neighbour = refl

refused : smaller excess in-all ≡ in-all
refused = refl
