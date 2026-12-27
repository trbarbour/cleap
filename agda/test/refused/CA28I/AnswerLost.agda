{-# OPTIONS --safe --cubical-compatible #-}

-- A client that goes on after a vetoed page, offered with the answer that comes again.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA28I.AnswerLost where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (one)
open import Saved.Controls using (small)
open import CA28I.Veto
open import CA28I.Compared
open import CA28I.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : run-by (handle small) 9 (one by none then one by all then done) ≡ just ((vetoed , (0 , 3)) ∷ (page-to (2 ∷ []) 3 cut , (0 , 3)) ∷ [])
  accepted = refl

  refused′ : run-by (going-on small) 9 (one by none then one by all then done) ≡ just ((vetoed , (0 , 3)) ∷ (page-to (2 ∷ []) 3 cut , (0 , 3)) ∷ [])
  refused′ = refl
