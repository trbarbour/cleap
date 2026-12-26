{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21M: the page behind the first payment starts with the second one.
-- expect: UnequalTerms
-- because: 2 != 4
module CA21M.PageShifted where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA21M.Client using (some; reply)

accepted : some 1 1 4 4 2 99 6 ≡ reply ((2 , 1) ∷ []) exhausted
accepted = refl

wrong : some 1 1 4 4 2 99 6 ≡ reply ((4 , 0) ∷ []) exhausted
wrong = refl
