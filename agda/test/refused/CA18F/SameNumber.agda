{-# OPTIONS --safe --cubical-compatible #-}

-- Eleven transitions of the older search and eleven microsteps don't give the same.
-- expect: UnequalTerms
-- because: [] != 1 ∷ [] of type List Nat
module CA18F.SameNumber where

open import Kics.Base
open import CA18F.Controls

accepted : new 18 ≡ old 11
accepted = refl

refused : new 11 ≡ old 11
refused = refl
