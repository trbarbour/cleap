{-# OPTIONS --safe --cubical-compatible #-}

-- The old release, with a text whose rows have z first. With `in-old 20` there is a text (40).
-- expect: UnequalTerms
-- because: nothing != just
module CA37T.OldReleaseReadsNew where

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
open import CA37T.OwnerRight using (gave)
open import CA37T.Controls using (at; in-new; in-old; plain)

gave-by : List Symbol → Release → Maybe (List Symbol)
gave-by t v = gave bundle-rows (bundle 1 4 1) 0 old (perform bundle-rows (bundle 1 4 1) 0 old (holding t 20) v (plain 9))

opaque
  unfolding more-counted more-countedᶜ from-list

  goes-on : gave-by (in-new 20) the-old ≡ just (at 40)
  goes-on = refl
