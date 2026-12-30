{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C: "z isn't 1" with the bound 2, in a branch where y is 1. The question isn't taken.
-- expect: UnequalTerms
-- because: nothing != just
module CA35C.WrongBranch where

open import Kics.Base
open import Kics.Runtime
open import CA35C.Bounds
open import CA35C.Controls

accepted : answered [] (z-isn't-1 1) 2 4 9 ≡ just (outcome [] exhausted)
accepted = refl

refused : answered [] (z-isn't-1 2) 2 4 9 ≡ just (outcome [] exhausted)
refused = refl
