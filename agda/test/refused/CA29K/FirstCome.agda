{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that keeps nothing free for open searches, offered with the output of the right one.
-- expect: UnequalTerms
-- because: 97 != 7 of type Nat
module CA29K.FirstCome where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA25I.Desk using (close)
open import CA27I.Controls using (wide)
open import CA29K.Room
open import CA29K.Frames using (notice; full)
open import CA29K.Compared
open import CA29K.Controls

open Sending wide frame notice full
open Wrong wide frame notice full

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : snd (run-by serve-one 2 0 25 (opens list 0 ∷ opens list 0 ∷ close 0 ∷ [])) ≡ 7
  accepted = refl

  refused′ : snd (run-by first-come 2 0 25 (opens list 0 ∷ opens list 0 ∷ close 0 ∷ [])) ≡ 7
  refused′ = refl
