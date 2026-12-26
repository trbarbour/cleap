{-# OPTIONS --safe --cubical-compatible #-}

-- A client that discards its session and saves the sum of its quotas, offered with the right pages.
-- expect: UnequalTerms
-- because: 100 != 3 of type Nat
module CA23A.QuotaSaved where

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

  accepted : counting right-rule (λ (_ : ⊤) → deep) 1 tt list 0 (one ∷ one ∷ []) ≡ page (2 ∷ []) 3 cut 0 ∷ page (1 ∷ []) 8 cut 3 ∷ []
  accepted = refl

  refused : counting adds-quota (λ (_ : ⊤) → deep) 1 tt list 0 (one ∷ one ∷ []) ≡ page (2 ∷ []) 3 cut 0 ∷ page (1 ∷ []) 8 cut 3 ∷ []
  refused = refl
