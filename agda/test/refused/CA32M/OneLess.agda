{-# OPTIONS --safe --cubical-compatible #-}

-- A second desk with one credit less than the number, offered as one that opens the text.
-- expect: UnequalTerms
-- because: CA26Q.Desk.Seen.unfunded 15 14 != CA26Q.Desk.Seen.opened 0 15 of
module CA32M.OneLess where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import Saved.Controls using (the-deep)
open import CA32M.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  opened-there : Declines.at-desk (with-credit 14) (going the-deep list (rest ∷ [])) ≡ Declines.at-desk (with-credit 15) (going the-deep list (rest ∷ []))
  opened-there = refl
