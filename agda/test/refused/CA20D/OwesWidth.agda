{-# OPTIONS --safe --cubical-compatible #-}

-- Two draws of one key owe one unit. The number in `part` is one less than the debt.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA20D.OwesWidth where

open import Kics.Base
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20D.Account
open import CA20D.Controls

accepted : waiting (from-start 0 twins) ≡ held [] [] (part 2 (a , a , tt) [] _ 0) ∷ []
accepted = refl

refused : waiting (from-start 0 twins) ≡ held [] [] (part 2 (a , a , tt) [] _ 1) ∷ []
refused = refl
