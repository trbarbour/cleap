{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C: the index is said to read no more bits than the list, also for a short line.
-- expect: UnequalTerms
-- because: false != true
module CA32C.IndexAlwaysLess where

open import Agda.Builtin.Nat using (_<_)
open import Kics.Base
open import CA32C.Controls using (line-reads)

index-less : Nat → Bool
index-less n = snd (fst (line-reads n)) < fst (fst (line-reads n))

neighbour : index-less 16 ≡ true
neighbour = refl

claim : index-less 8 ≡ true
claim = refl
