{-# OPTIONS --safe --cubical-compatible #-}

-- Each test gets its limit, though less is left.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA25N.LimitIsAGift where

open import Kics.Base
open import CA25N.Controls
open import CA25N.Purse
open import CA25N.Restored
open import CA25N.Series

accepted : found (at-most (purse 10 4)) (purse 15 90) (good ∷ good ∷ []) ≡ true ∷ false ∷ []
accepted = refl

refused : found (at-most (purse 10 4)) (purse 15 90) (good ∷ good ∷ []) ≡ true ∷ true ∷ []
refused = refl
