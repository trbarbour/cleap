{-# OPTIONS --safe --cubical-compatible #-}

-- The 7 that is held across the pause is the left one. The equal value that comes after it is another occurrence.
-- expect: UnequalTerms
-- because: inl refl != inr refl
module CA11F.OtherOccurrence where

open import Kics.Base
open import CA11F.Labelled
open import CA11F.Controls using (sevens; sevens⁺; held)

accepted : read (so-far⁺ (sevens⁺ 3)) (carry 1 (sevens⁺ 2) held) ≡ inl refl
accepted = refl

refused : read (so-far⁺ (sevens⁺ 3)) (carry 1 (sevens⁺ 2) held) ≡ inr refl
refused = refl
