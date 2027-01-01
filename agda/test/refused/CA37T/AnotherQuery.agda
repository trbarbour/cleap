{-# OPTIONS --safe --cubical-compatible #-}

-- A restart with the text of another query. `CA37T.Controls.older-is` has one of this query.
-- expect: UnequalTerms
-- because: nothing != just
module CA37T.AnotherQuery where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA35I.Bundles using (bundle)
open import CA36I.Envelope using (queries-of)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old)
open import CA37J.Owner using (holding)
open import CA37T.Owner
open import CA37T.Controls using (at; from)
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)

opaque
  unfolding more-counted more-countedᶜ from-list

  goes-on : from (save (owner-of (queries-of bundle-rows) (bundle 1 4 2)) 0 20) 20 ≡ just (holding (at 20) 20)
  goes-on = refl
