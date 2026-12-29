{-# OPTIONS --safe --cubical-compatible #-}

-- One transition further than any pages of 4 can come with a credit of 21.
-- expect: UnequalTerms
-- because: 9 != 10 of type Nat
module CA33M.OneFurther where

open import Kics.Base
open import CA33M.Planning
open import CA33M.Controls

further : most 8 4 (with-pages 21 9) ≡ 10
further = refl
