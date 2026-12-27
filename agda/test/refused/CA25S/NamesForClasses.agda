{-# OPTIONS --safe --cubical-compatible #-}

-- If the caller says x = z, the two names are one free bit and need two cases.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA25S.NamesForClasses where

open import Kics.Base
open import CA25S.Controls

accepted : fst (case-numbers [] apart) ≡ 4
accepted = refl

refused : fst (case-numbers equal apart) ≡ 4
refused = refl
