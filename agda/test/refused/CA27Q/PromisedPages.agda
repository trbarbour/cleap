{-# OPTIONS --safe --cubical-compatible #-}

-- A page promised to a search though another one may use up the allowance.
-- expect: UnequalTerms
-- because: out-of-pages []
module CA27Q.PromisedPages where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (answered)
open import CA25I.Controls using (at-number; opens)
open import CA25I.Desk using (tell)
open import CA26Q.Desk using (reserving)
open import CA27Q.Shared
open import CA27Q.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Alone, it has its 3 transitions.
  accepted : run reserving 9 0 7 2 (opens list (at-number 0) ∷ opens list (at-number 0) ∷ tell 1 (pages 3) ∷ [])
    ≡ in-place 0 0 ∷ in-place 1 0 ∷ makes 3 (ok (answered (2 ∷ []) 3 cut)) ∷ []
  accepted = refl

  refused′ : run reserving 9 0 7 2 (opens list (at-number 0) ∷ opens list (at-number 0) ∷ tell 0 (pages 5) ∷ tell 1 (pages 3) ∷ [])
    ≡ in-place 0 0 ∷ in-place 1 0 ∷ makes 5 (ok (answered (2 ∷ []) 5 cut)) ∷ makes 2 (ok (answered [] 2 cut)) ∷ []
  refused′ = refl
