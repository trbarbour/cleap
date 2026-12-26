{-# OPTIONS --safe --cubical-compatible #-}

-- A client that saves the sum of its quotas in place of its transitions. Its first page is
-- right. The second begins past the end, and has lost an answer.
-- expect: UnequalTerms
-- because: [] != 1 ∷ []
module CA21B.SummedQuotas where

open import Kics.Base
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21B.Controls using (self)
open import CA21B.Paging

-- The page after a first one of 1 answer within 100.
second : Nat → List Nat
second T = fst (more (1 answers-within 100) (go-back self 1 deep T))

opaque
  unfolding more

  -- That page made 3 transitions.
  accepted : second 3 ≡ 1 ∷ []
  accepted = refl

  refused : second 100 ≡ 1 ∷ []
  refused = refl
