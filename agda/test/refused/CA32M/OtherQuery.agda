{-# OPTIONS --safe --cubical-compatible #-}

-- A text of one query, offered as one that another query goes on from.
-- expect: UnequalTerms
-- because: CA26Q.Desk.Seen.refused Saved.Header.Refusal.other-query !=
module CA32M.OtherQuery where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import Saved.Controls using (the-deep; the-twin)
open import CA32M.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  goes-on-too : Declines.at-desk (with-credit 99) (going the-twin list (rest ∷ [])) ≡ Declines.at-desk (with-credit 99) (going the-deep list (rest ∷ []))
  goes-on-too = refl
