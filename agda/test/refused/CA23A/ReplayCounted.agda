{-# OPTIONS --safe --cubical-compatible #-}

-- A client that counts the transitions made again as new ones, offered with the right pages.
-- expect: UnequalTerms
-- because: 8 != 5 of type Nat
module CA23A.ReplayCounted where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA23A.Compared
open import CA23A.Controls
open import CA23A.Paging

opaque
  unfolding more-counted from-list

  accepted : counting right-rule (λ (_ : ⊤) → deep) 1 tt list 0 (short) ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 5 cut 3 ∷ page (1 ∷ []) 8 cut 5 ∷ []
  accepted = refl

  refused : counting adds-replay (λ (_ : ⊤) → deep) 1 tt list 0 (short) ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 5 cut 3 ∷ page (1 ∷ []) 8 cut 5 ∷ []
  refused = refl
