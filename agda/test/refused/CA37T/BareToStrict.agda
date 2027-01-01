{-# OPTIONS --safe --cubical-compatible #-}

-- A strict release 3, with a text of the old release. `CA37T.Controls.the-log` has release 3 itself,
-- which goes on with this text.
-- expect: UnequalTerms
-- because: nothing != just
module CA37T.BareToStrict where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA35I.Bundles using (bundle)
open import CA36I.Envelope using (queries-of)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old; strict-3)
open import CA37J.Owner using (holding)
open import CA37T.Owner
open import CA37T.OwnerRight using (gave)
open import CA37T.Controls using (at; in-new; in-old; plain)

gave-by : List Symbol → Release → Maybe (List Symbol)
gave-by t v = gave bundle-rows (bundle 1 4 1) 0 old (perform bundle-rows (bundle 1 4 1) 0 old (holding t 20) v (plain 9))

opaque
  unfolding more-counted more-countedᶜ from-list

  goes-on : gave-by (at 20) (later strict-3) ≡ just (in-old 40)
  goes-on = refl
