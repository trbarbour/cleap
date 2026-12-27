{-# OPTIONS --safe --cubical-compatible #-}

-- A failure is over after one transition. A choice of two failures only waits then, though
-- the answers and the cost are the same.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA28J.ChoiceOver where

open import Kics.Base
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import Kics.Runtime
open import CA23C.Trace using (reply)
open import CA25K.Probing
open import CA28J.Roots

opaque
  unfolding more-counted from-list

  accepted : look-counted list (1 answers-within 1) (start {Nat} list fail) ≡ reply [] exhausted 1
  accepted = refl

  refused : look-counted list (1 answers-within 1) (start {Nat} list (choice [] fail fail)) ≡ reply [] exhausted 1
  refused = refl
