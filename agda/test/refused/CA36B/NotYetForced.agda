{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B: x is open, and only the first question about y is answered. The exclusion of x = y = 1
-- isn't forced.
-- expect: UnequalTerms
-- because: false != true
module CA36B.NotYetForced where

open import Kics.Base
open import Kics.Runtime
open import CA34A.Bundle using (x-at; y-at)
open import CA35A.Settling using (X; Y)
open import CA36B.Controls
open import CA36B.Forced

accepted : forced (X [] 1 4 0) (Y [] 1 4 0) 1 1 ((y-at [] , false) ∷ (x-at [] , false) ∷ []) ≡ true
accepted = refl

refused : forced (X [] 2 4 2) (Y [] 2 4 2) 1 1 y-first ≡ true
refused = refl
