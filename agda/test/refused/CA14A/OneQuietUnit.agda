{-# OPTIONS --safe --cubical-compatible #-}

-- The next unit brings nothing, which is less than silence at the bound.
-- expect: UnequalTerms
-- because: != [] of type (List Nat)
module CA14A.OneQuietUnit where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable
open import CA14A.Bound using (one-budget)
open import CA14A.Controls

accepted : Harmless (Left 1 [] wasted)
accepted = one-budget (Left 1 [] wasted) refl

refused : Harmless (Left 1 [] later)
refused = one-budget (Left 1 [] later) refl
