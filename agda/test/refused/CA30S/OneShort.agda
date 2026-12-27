{-# OPTIONS --safe --cubical-compatible #-}

-- A page that is one symbol too long, offered with the size of what is sent if it fits.
-- expect: UnequalTerms
-- because: 126 != 127 of type Nat
module CA30S.OneShort where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA27I.Controls using (wide)
open import CA29K.Controls using (last-size)
open import CA29K.Room using (says)
open import CA30L.Kept using (Sums; owing)
open import CA30M.Returning using (keep-it)
open import CA30S.Joined
open import CA30S.Compared
open import CA30S.Controls


opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : snd (run keep-it 8 30 99 (46 + (last-size 0 12 + last-size 1 8)) 2 (Turns list list)) ≡ 46 + (last-size 0 18 + last-size 1 8)
  accepted = refl

  refused′ : snd (run keep-it 8 30 99 (45 + (last-size 0 12 + last-size 1 8)) 2 (Turns list list)) ≡ 46 + (last-size 0 18 + last-size 1 8)
  refused′ = refl
