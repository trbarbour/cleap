{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: a branch that offers nothing but v is taken for one without v.
-- expect: UnequalTerms
-- because: nothing != just
module CA36C.EmptyIsNeedless where

open import Kics.Base
open import CA35C.Asked
open import CA36C.Controls using (y-is-x)
open import CA36C.Presets

accepted : Vacuous y-is-x second 1 2
accepted = refl

refused : Vacuous y-is-x second 1 1
refused = refl
