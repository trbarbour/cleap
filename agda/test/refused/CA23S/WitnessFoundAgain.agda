{-# OPTIONS --safe --cubical-compatible #-}

-- The first witness at more fuel isn't the one that the tuple had.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA23S.WitnessFoundAgain where

open import Kics.Base
open import CA23S.Controls

accepted : private-bits (refined 1 (x-true 1 (inr (inl refl)))) ≡ private-bits (x-true 1 (inr (inl refl)))
accepted = refl

refused : private-bits (x-true 2 (inr (inl refl))) ≡ private-bits (x-true 1 (inr (inl refl)))
refused = refl
