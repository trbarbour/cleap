{-# OPTIONS --safe --cubical-compatible #-}

-- A checkpoint of the reference, replayed by a search that opens its waiting choices one at
-- a time. It gives the same answers in the same order, but the numbers of transitions in
-- the checkpoint aren't its own.
-- expect: UnequalTerms
-- because: 7 ∷ [] != []
module CA20K.OtherCost where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA17A.Controls using (pairs)
open import CA20K.Controls

opaque
  unfolding more-alike

  accepted : next 1 pairs (of 1) (2 answers-within 100) ≡ fst (more (2 answers-within 100) (snd (serve (of 1) (by-rounds 1 pairs))))
  accepted = refl

  refused : paced-next (of 1) (2 answers-within 100) ≡ fst (more (2 answers-within 100) (snd (serve (of 1) (by-rounds 1 pairs))))
  refused = refl
