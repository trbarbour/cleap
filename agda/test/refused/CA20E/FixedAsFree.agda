{-# OPTIONS --safe --cubical-compatible #-}

-- The visible bit fixes one of the two local bits. Counted by the number of local bits, the factor would be four.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA20E.FixedAsFree where

open import Kics.Base
open import CA19D.Controls using (two ; follows₁ ; follows₂)
open import CA20E.Controls

accepted : factors (two follows₁ follows₂) ≡ 1 ∷ 2 ∷ []
accepted = refl

refused : factors (two follows₁ follows₂) ≡ 1 ∷ 4 ∷ []
refused = refl
