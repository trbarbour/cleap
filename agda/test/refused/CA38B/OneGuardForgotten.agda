{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: two pairs are to be taken out, and one guard is said to do it. The row of (1 , 0) would come back.
-- expect: UnequalTerms
-- because: of type Nat
module CA38B.OneGuardForgotten where

open import Kics.Base
open import CA35B.Language
open import CA38B.Fast
open import CA38B.Controls

accepted : quick-two (meant apart-pairs) 2 ≡ just (two 1 0 2 2 [])
accepted = refl

refused : quick-two (meant apart-pairs) 2 ≡ just (two 2 2 2 2 [])
refused = refl
