{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L: an empty pair in a ring divides nothing, since there is another way. In the middle of a chain it does.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA37L.WayRound where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA36D.Regions using (regions)
open import CA37L.Controls

accepted : size (regions (without ((m₁ , m₂) ∷ chain))) ≡ 2
accepted = refl

refused : size (regions (without ((m₁ , m₂) ∷ ring))) ≡ 2
refused = refl
