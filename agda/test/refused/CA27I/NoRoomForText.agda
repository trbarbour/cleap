{-# OPTIONS --safe --cubical-compatible #-}

-- The client that keeps no room for the text, offered with the text that has to be there.
-- expect: UnequalTerms
-- because: [] !=
module CA27I.NoRoomForText where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (read)
open import Kics.Runtime using (cut)
open import CA23D.Limited using (answered; there)
open import CA27I.Bounded hiding (refused)
open import CA27I.Compared
open import CA27I.Controls
import CA27I.Wire as W

opaque
  unfolding more-counted more-countedᶜ from-list

  sent : (room : Nat) → Set
  sent R = numbers-by (greedy wide wire W.notice) R first-page ≡ 3 ∷ 2 ∷ 15 ∷ 0 ∷ 1 ∷ 1 ∷ read (text 15)

  accepted : sent (13 + size 15)
  accepted = refl

  refused : sent (12 + size 15)
  refused = refl
