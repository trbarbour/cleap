{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that keeps the room of an opening that was withheld, offered with what the right one sends.
-- expect: UnequalTerms
-- because: 52 != 62 of type Nat
module CA30L.Unreturned where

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

  accepted : snd (run 4 99 0 (22 + last-size 0 8) 2 Again) ≡ 22 + last-size 1 8
  accepted = refl

  refused′ : snd (run-by unreturned 4 99 0 (22 + last-size 0 8) 2 Again) ≡ 22 + last-size 1 8
  refused′ = refl
