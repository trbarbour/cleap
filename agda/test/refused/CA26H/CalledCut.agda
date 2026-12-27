{-# OPTIONS --safe --cubical-compatible #-}

-- A page that the allowance stopped, taken for one that the search cut.
-- expect: UnequalTerms
-- because: != passed (answered [] 7 cut) of type
module CA26H.CalledCut where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA11J.Rounds using (_answers-within_)
open import CA23D.Limited hiding (refused)
open import Saved.Header using (as-stored)
open import CA26H.Paged
open import CA26H.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : ask 3 4 as-stored list 3 (work 9 ∷ page (1 answers-within 4) ∷ []) ≡ saw ((passed there , (3 , 0)) ∷ (passed (answered [] 7 cut) , (0 , 4)) ∷ [] , stored 7)
  accepted = refl

  refused′ : ask 3 4 as-stored list 3 (work 9 ∷ page (1 answers-within 5) ∷ []) ≡ saw ((passed there , (3 , 0)) ∷ (passed (answered [] 7 cut) , (0 , 4)) ∷ [] , stored 7)
  refused′ = refl
