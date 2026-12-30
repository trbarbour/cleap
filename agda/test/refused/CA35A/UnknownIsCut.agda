{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35A: an open verdict is taken for "cut", where the search ended.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA35A.UnknownIsCut where

open import Kics.Base
open import Kics.Runtime
open import CA35A.Controls

accepted : last not-equal 9 0 1 ≡ outcome (fst (first not-equal 9 0 1)) cut
accepted = refl

refused : last not-equal 9 0 2 ≡ outcome (fst (first not-equal 9 0 2)) cut
refused = refl
