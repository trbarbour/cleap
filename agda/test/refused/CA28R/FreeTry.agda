{-# OPTIONS --safe --cubical-compatible #-}

-- A page that wasn't sent, offered as one that costs nothing.
-- expect: UnequalTerms
-- because: 13 != 20 of type Nat
module CA28R.FreeTry where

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

  accepted : ask 8 20 (12 + size 15) list 8 (work 9 ∷ one ∷ []) ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 7)) ∷ []) (4 + size 8) (text 8) 13
  accepted = refl

  refused′ : ask 8 20 (12 + size 15) list 8 (work 9 ∷ one ∷ []) ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 7)) ∷ []) (4 + size 8) (text 8) 20
  refused′ = refl
