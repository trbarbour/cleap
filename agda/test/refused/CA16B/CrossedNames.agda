{-# OPTIONS --safe --cubical-compatible #-}

-- The two items have each other's names. Their values are as they should be.
-- expect: UnequalTerms
-- because: inr refl != inl refl
module CA16B.CrossedNames where

open import Kics.Base
open import CA11F.Labelled using (Entry)
open import CA13C.Delivery using (go; take)
open import CA16B.Once using (given-from)
open import CA16B.Controls using (halved; crossed)

accepted : given-from (go 1 ∷ take ∷ []) halved ≡ (7 , inl refl) ∷ []
accepted = refl

refused : given-from (go 1 ∷ take ∷ []) crossed ≡ (7 , inl refl) ∷ []
refused = refl
