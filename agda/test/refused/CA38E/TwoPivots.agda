{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38E: the totals of two pivots are added. Most fives have both pivots in them, so they are counted twice.
-- expect: UnequalTerms
-- because: 10 != 5 of type Nat
module CA38E.TwoPivots where

open import Kics.Base
open import CA37E.Blocks using (missed)
open import CA38E.Controls using (six ; full ; p₀ ; p₁)
open import CA38E.Evidence using (pivot)

neighbour : pivot p₁ full ≡ missed six ((tt , false) ∷ [])
neighbour = refl

refused : pivot p₀ full + pivot p₁ full ≡ missed six ((tt , false) ∷ [])
refused = refl
