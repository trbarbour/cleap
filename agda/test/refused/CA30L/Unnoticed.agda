{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that doesn't notice that a text grows, offered as one that keeps to its room.
-- expect: UnequalTerms
-- because: 62 != 61 of type Nat
module CA30L.Unnoticed where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA29K.Controls using (last-size)
open import CA30L.Kept
open import CA30L.Compared
open import CA30L.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : snd (run 3 8 4 (20 + last-size 0 12) 1 Grows) ≡ 14 + last-size 0 8
  accepted = refl

  refused′ : snd (run-by unnoticed 3 8 4 (20 + last-size 0 12) 1 Grows) ≡ 20 + last-size 0 12
  refused′ = refl
