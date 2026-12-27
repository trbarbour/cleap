{-# OPTIONS --safe --cubical-compatible #-}

-- The name of a closed search, used for the one that has its slot now.
-- expect: UnequalTerms
-- because: nobody !=
module CA26Q.NameAgain where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (answered)
open import CA25I.Controls using (at-number; long; opens; one)
open import CA25I.Desk using (tell; close)
open import CA26Q.Desk
open import CA26Q.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : run reserving 9 1 99 (opens list (at-number 0) ∷ close 0 ∷ opens list (at-number 0) ∷ tell 1 one ∷ [])
    ≡ (opened 0 0 , (0 , long 0)) ∷ free closed ∷ (opened 1 0 , (0 , long 0)) ∷ free (ok (answered (2 ∷ []) 3 cut)) ∷ []
  accepted = refl

  refused′ : run reserving 9 1 99 (opens list (at-number 0) ∷ close 0 ∷ opens list (at-number 0) ∷ tell 0 one ∷ [])
    ≡ (opened 0 0 , (0 , long 0)) ∷ free closed ∷ (opened 1 0 , (0 , long 0)) ∷ free (ok (answered (2 ∷ []) 3 cut)) ∷ []
  refused′ = refl
