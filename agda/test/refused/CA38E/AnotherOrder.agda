{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38E: the same five in another order is taken for other evidence. The book keeps one entry, the largest: 3, not 1 and 3 and 2.
-- expect: UnequalTerms
-- because: 3 != 6 of type Nat
module CA38E.AnotherOrder where

open import Kics.Base
open import CA38E.Controls using (twice ; p₁)
open import CA38E.Evidence using (pivot ; take-in)

neighbour : pivot p₁ (take-in twice []) ≡ 3
neighbour = refl

refused : pivot p₁ (take-in twice []) ≡ 6
refused = refl
