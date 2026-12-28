{-# OPTIONS --safe --cubical-compatible #-}

-- A second desk with a credit of just the number, offered as one that sends the page.
-- expect: UnequalTerms
-- because: CA24A.Declining.Seen.declined 15 0 !=
module CA32M.CreditT where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import Saved.Controls using (the-deep)
open import CA32M.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  sent : Declines.at-desk (with-credit 15) (going the-deep list (rest ∷ [])) ≡ in-full
  sent = refl
