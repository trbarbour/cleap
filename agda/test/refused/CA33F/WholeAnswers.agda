{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F: two answers of 1, where 1 was certain already, take nothing off what is promised. The
-- choice still gives 3, so it may not be dropped for the discount 1. With answers of 2 it may.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA33F.WholeAnswers where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA32D.Many using (gain)
open import CA33F.Controls
open import CA33F.Right using (nothing-lost)

accepted : gain two-each three ≤ 1
accepted = nothing-lost one-each two-each (λ _ _ → tt) three 1 first-two refl

refused : gain one-each three ≤ 1
refused = nothing-lost one-each one-each (λ _ _ → tt) three 1 first-two refl
