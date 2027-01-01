{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38E: one tuple six times. All six entries are added, not only those with a pivot. They count 6, and the sum misses 5, so 32 stands against 31.
-- expect: UnequalTerms
-- because: 32 != 31 of type Nat
module CA38E.EveryFive where

open import Kics.Base
open import CA37E.Blocks using (singles ; pairs ; triples ; fours)
open import CA38E.Controls using (six ; full)
open import CA38E.Evidence using (best ; total)

neighbour : (singles six + triples six) + best full ≡ (1 + pairs six) + fours six
neighbour = refl

refused : (singles six + triples six) + total full ≡ (1 + pairs six) + fours six
refused = refl
