{-# OPTIONS --safe --cubical-compatible #-}

-- The plan with its short page last, offered with the credit that is enough if it comes first.
-- expect: UnequalTerms
-- because: CA24A.Declining.Seen.declined 16 14 !=
module CA33M.ShortOneLast where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (answered)
open import Kics.Runtime using (cut; exhausted)
open import CA33M.Planning
open import CA33M.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  sent : at-desk list (with-pages 22 3) (pages-for (4 ∷ 4 ∷ 2 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ makes-to 2 (11 ∷ []) 18 exhausted ∷ [])
  sent = refl
