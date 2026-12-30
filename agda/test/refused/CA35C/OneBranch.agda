{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C: "z isn't y" is taken for an answer about the branch y = 1 only.
-- expect: UnequalTerms
-- because: [] != (2 , 2) ∷ []
module CA35C.OneBranch where

open import Kics.Base
open import Kics.Runtime
open import CA35C.Controls

accepted : ends z-isn't-y 3 ≡ outcome ((2 , 1) ∷ []) exhausted
accepted = refl

refused : ends z-isn't-y 6 ≡ outcome ((2 , 2) ∷ []) exhausted
refused = refl
