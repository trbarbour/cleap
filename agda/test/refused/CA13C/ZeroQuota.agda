{-# OPTIONS --safe --cubical-compatible #-}

-- Quotas that stay zero never add up to the work.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA13C.ZeroQuota where

open import Kics.Base
open import CA11F.Controls using (at-root; sevens)
open import CA11F.Work using (work)
open import CA13C.Delivery

accepted : Reaches (λ _ → 1) (work (at-root 1 sevens))
accepted = 2 , tt

refused : Reaches (λ _ → 0) (work (at-root 1 sevens))
refused = 2 , tt
