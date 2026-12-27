{-# OPTIONS --safe --cubical-compatible #-}

-- The second success has too little fuel for the record that it gets, and the end is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA27N.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA27N.Again
open import CA27N.Controls
open import CA27N.Reads

accepted : served-from 2 1 ≡ outcome (7 ∷ []) cut
accepted = refl

refused : served-from 2 1 ≡ outcome (7 ∷ []) exhausted
refused = refl
