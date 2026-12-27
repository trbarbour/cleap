{-# OPTIONS --safe --cubical-compatible #-}

-- A client that pays back a page that it didn't send, offered with the lines of the right one.
-- expect: UnequalTerms
-- because: != 3 ∷ 8 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 8 ∷ read (text 8) of type List Nat
module CA28R.PaidBack where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (read)
open import CA27I.Controls using (wide; text; size; one)
open import Saved.Funded using (work; there)
open import CA28R.Session
open import CA28R.Frames using (notice)
open import CA28R.Compared
open import CA28R.Controls

open Sending wide frame notice

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : snd (lines-by handle 10 (14 + size 8) tries) ≡ 3 ∷ 8 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 8 ∷ read (text 8)
  accepted = refl

  refused′ : snd (lines-by (refunding wide frame notice) 10 (14 + size 8) tries) ≡ 3 ∷ 8 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 8 ∷ read (text 8)
  refused′ = refl
