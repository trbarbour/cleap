{-# OPTIONS --safe --cubical-compatible #-}

-- The page that brings the last answer, offered as the end of the search. A page that goes on to 18 is.
-- expect: UnequalTerms
-- because: cut != exhausted of type Kics.Runtime.Status
module CA35M.LastAnswer where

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

  goes-on : at-desk list (with-pages 16 1) ((3 answers-within 10) ∷ []) ≡ begun (makes-to 10 (1 ∷ 11 ∷ []) 18 exhausted ∷ [])
  goes-on = refl

  stops-there : at-desk list (with-pages 16 1) ((2 answers-within 10) ∷ []) ≡ begun (makes-to 9 (1 ∷ 11 ∷ []) 17 exhausted ∷ [])
  stops-there = refl
