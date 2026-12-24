{-# OPTIONS --safe --cubical-compatible #-}

-- A count isn't well defined on finite sets.
-- expect: UnequalTerms
-- because: x + x != x of type Nat
module CA9C.CountAsSet where

open import Kics.Base
open import Kics.Bag
open import CA9C.Observers

control : any-at-all (0 ∷ 0 ∷ []) ≡ any-at-all (0 ∷ [])
control = set-score either (λ _ → true) either-comm either-idem (drop tt)

wrong : how-many (0 ∷ 0 ∷ []) ≡ how-many (0 ∷ [])
wrong = set-score adding (λ _ → 1) adding-comm (λ x → refl) (drop tt)
