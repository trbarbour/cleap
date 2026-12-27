{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that keeps free what the texts needed before, offered as one that keeps to its room.
-- expect: UnequalTerms
-- because: 63 != 62 of type Nat
module CA29K.GrowsPast where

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

size-by : (_ → Desk wide → Served) → (room : Nat) → _ → Nat
size-by f R cs = snd (run-by f 3 5 (R + last-size 0 10) cs)

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : size-by serve-one 20 Grows ≡ 14 + last-size 0 8
  accepted = refl

  refused′ : size-by as-it-was 20 Grows ≡ 20 + last-size 0 10
  refused′ = refl
