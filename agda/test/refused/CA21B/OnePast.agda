{-# OPTIONS --safe --cubical-compatible #-}

-- A number that is one larger than the whole search, taken for the end of it.
-- expect: UnequalTerms
-- because: nothing != just ([] , 10)
module CA21B.OnePast where

open import Kics.Base
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21B.Controls using (self)
open import CA21B.Paging

opaque
  unfolding more more-counted

  accepted : one-page self 1 deep 9 (1 answers-within 100) ≡ just ([] , 9)
  accepted = refl

  refused : one-page self 1 deep 10 (1 answers-within 100) ≡ just ([] , 10)
  refused = refl
