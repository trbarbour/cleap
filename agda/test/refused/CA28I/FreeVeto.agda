{-# OPTIONS --safe --cubical-compatible #-}

-- The page after a veto, promised without asking that the allowance covers both.
-- expect: UnequalTerms
-- because: CA26H.Paged.Seen.out-of-pages []
module CA28I.FreeVeto where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (one)
open import CA28I.Veto
open import CA28I.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : run 0 6 list 0 (one by none then one by all then done) ≡ just (((vetoed , (0 , 3)) ∷ (page-to (2 ∷ []) 3 cut , (0 , 3)) ∷ []) , stored 3)
  accepted = refl

  refused′ : run 0 5 list 0 (one by none then one by all then done) ≡ just (((vetoed , (0 , 3)) ∷ (page-to (2 ∷ []) 3 cut , (0 , 3)) ∷ []) , stored 3)
  refused′ = refl
