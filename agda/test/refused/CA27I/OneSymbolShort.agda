{-# OPTIONS --safe --cubical-compatible #-}

-- The page and its text, offered for a room that has one symbol less.
-- expect: UnequalTerms
-- because: withheld !=
module CA27I.OneSymbolShort where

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
  sent R = ask 8 R list 8 first-page ≡ saw ((ok there , 8) ∷ (ok (answered (1 ∷ []) 15 cut) , 0) ∷ []) (13 + size 15) (text 15)

  accepted : sent (13 + size 15)
  accepted = refl

  refused : sent (12 + size 15)
  refused = refl
