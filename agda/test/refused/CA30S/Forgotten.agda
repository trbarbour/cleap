{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that forgets the replay of a page that wasn't sent, offered with what the right one sets aside.
-- expect: UnequalTerms
-- because: 0 != 8 of type Nat
module CA30S.Forgotten where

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

-- What is set aside after the last command, before the first word at the end.
aside-after : Nat → List Sums → Nat
aside-after _       []              = 0
aside-after zero    (owing _ a ∷ _) = a
aside-after (suc n) (_ ∷ ws)        = aside-after n ws

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : aside-after 4 (sums keep-it 5 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two list list)) ≡ 8
  accepted = refl

  refused′ : aside-after 4 (W.books-by W.stale 5 (says wide (Two list list)) (desk 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2)) ≡ 8
  refused′ = refl
