{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA39A.NoGuard where

open import Kics.Base
open import CA39A.Controls using (cost)

neighbour : cost (λ _ _ → true) 0 ≡ 0
neighbour = refl

wrong : cost (λ _ _ → false) 0 ≡ 0
wrong = refl
