{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37E: a tuple is in all five blocks, and the sum with the fours is called the union of 16. It is one too small.
-- expect: UnequalTerms
-- because: 60 != 61 of type Nat
module CA37E.SumIsUnion where

open import Kics.Base
open import CA37E.Blocks using (singles ; pairs ; triples ; fours)
open import CA37E.Chain using (chain)

neighbour : singles (chain true) + triples (chain true) ≡ (15 + pairs (chain true)) + fours (chain true)
neighbour = refl

refused : singles (chain false) + triples (chain false) ≡ (16 + pairs (chain false)) + fours (chain false)
refused = refl
