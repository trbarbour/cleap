{-# OPTIONS --safe --cubical-compatible #-}

-- The right-first result, exhausted and with the right bag, isn't the run that CA8's certificate asks for.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA10B.ThisRun where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs
open import CA10B.Mirror
open import CA10B.Examples

accepted : resultᴿ (up-to 2) 2 ≡ outcome (reverse (answers (result (up-to 2) 2))) exhausted
accepted = refl

refused : resultᴿ (up-to 2) 2 ≡ search 2 [] (tree (up-to 2))
refused = refl
