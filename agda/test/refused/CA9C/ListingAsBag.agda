{-# OPTIONS --safe --cubical-compatible #-}

-- A score that sees the order isn't well defined on bags.
-- expect: UnequalTerms
-- because: x != y of type List
module CA9C.ListingAsBag where

open import Kics.Base
open import Kics.Bag
open import CA9C.Observers

control : how-many (0 ∷ 1 ∷ []) ≡ how-many (1 ∷ 0 ∷ [])
control = bag-score adding (λ _ → 1) adding-comm swap

wrong : in-order (0 ∷ 1 ∷ []) ≡ in-order (1 ∷ 0 ∷ [])
wrong = bag-score listing one (λ x y → refl) swap
