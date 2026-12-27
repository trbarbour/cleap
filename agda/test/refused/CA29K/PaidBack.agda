{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that pays back a page that it didn't send, offered with the new work of the right one.
-- expect: UnequalTerms
-- because: 30 != 17 of type Nat
module CA29K.PaidBack where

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

tried : List (Line wide) → Nat
tried []                         = 0
tried ((_ , (_ , (n , _))) ∷ ls) = n + tried ls

tried-by : (_ → Desk wide → Served) → Nat
tried-by f = tried (fst (run-by f 5 17 (24 + last-size 0 8) Tries))

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : tried-by serve-one ≡ 17
  accepted = refl

  refused′ : tried-by refunding ≡ 17
  refused′ = refl
