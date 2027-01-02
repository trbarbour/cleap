{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: with x up to 2 one guard is said to be enough for the condition that needs two.
-- expect: UnequalTerms
-- because: of type Bool
module CA38B.OneIsEnoughAtTwo where

open import Kics.Base
open import CA35B.Language
open import CA38B.Controls
open import CA38B.Small

accepted : within-two (need (meant apart-pairs) 2) ≡ true
accepted = refl

refused : within-one (need (meant apart-pairs) 2) ≡ true
refused = refl
