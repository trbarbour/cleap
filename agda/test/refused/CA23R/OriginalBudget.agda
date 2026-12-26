{-# OPTIONS --safe --cubical-compatible #-}

-- Each third search starts with the limit of the whole.
-- expect: UnequalTerms
-- because: 6 != 5 of type Nat
module CA23R.OriginalBudget where

open import Kics.Base
open import Kics.Runtime
open import CA22J.Controls using (whole ; one-more)
open import CA23R.Routes
open import CA23R.Controls

accepted : served (own-state one-more 3) 3 ≡ whole one-more 3
accepted = refl

refused : served (whole-limit one-more 3) 3 ≡ whole one-more 3
refused = refl
