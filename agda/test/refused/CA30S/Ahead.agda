{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that keeps the room for a page that wasn't sent, offered with the number of lines of the right one.
-- expect: UnequalTerms
-- because: 8 != 6 of type Nat
module CA30S.Ahead where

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

lines : {A : Set} → List A → Nat
lines []       = 0
lines (_ ∷ xs) = suc (lines xs)

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : lines (fst (run keep-it 9 22 99 (25 + (last-size 0 8 + last-size 1 6)) 2 (Two list list))) ≡ 6
  accepted = refl

  refused′ : lines (W.serve-by W.ahead 9 (says wide (Two list list)) (desk 22 99 (25 + (last-size 0 8 + last-size 1 6)) 2)) ≡ 6
  refused′ = refl
