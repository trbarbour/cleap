{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: the caller is said to give the outcome that is wanted for every request.
-- expect: UnequalTerms
-- because: nothing != just
module CA36C.NoOutcome where

open import Kics.Base
open import CA35C.Asked
open import CA36C.Client
open import CA36C.Controls using (x≤1)

accepted : ask-without [] x≤1 second 1 2 1 9 ≡ just (excluded x≤1 second 1 2 1 9)
accepted = refl

refused : ask-without [] [] second 1 2 1 9 ≡ just (excluded [] second 1 2 1 9)
refused = refl
