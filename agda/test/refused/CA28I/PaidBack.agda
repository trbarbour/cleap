{-# OPTIONS --safe --cubical-compatible #-}

-- A client that pays vetoed pages back, offered with the lines of the right one.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA28I.PaidBack where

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

  accepted : run-by (handle small) 3 (asks small none (one ∷ one ∷ [])) ≡ just ((vetoed , (0 , 3)) ∷ (vetoed , (0 , 0)) ∷ [])
  accepted = refl

  refused′ : run-by (refunding small) 3 (asks small none (one ∷ one ∷ [])) ≡ just ((vetoed , (0 , 3)) ∷ (vetoed , (0 , 0)) ∷ [])
  refused′ = refl
