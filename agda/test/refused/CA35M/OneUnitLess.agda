{-# OPTIONS --safe --cubical-compatible #-}

-- Three pages with one answer each, with one unit of credit less than the start of the last one needs.
-- expect: UnequalTerms
-- because: CA24A.Declining.Seen.declined 15 14 !=
module CA35M.OneUnitLess where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA33M.Controls using (with-pages; at-desk; begun; makes-to)
open import CA35M.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  enough : at-desk list (with-pages 23 3) (one-each 3) ≡ three-come
  enough = refl

  one-less : at-desk list (with-pages 22 3) (one-each 3) ≡ three-come
  one-less = refl
