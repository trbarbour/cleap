{-# OPTIONS --safe --cubical-compatible #-}

-- A second part that ignores the value doesn't merge the occurrences of the first.
-- expect: UnequalTerms
-- because: 5 ∷ [] != [] of type List Nat
module CA10G.LostOccurrence where

open import Kics.Base
open import Kics.Runtime
open import CA9C.Observers using (all-answers)
open import CA9C.Cases using (two-zeros)

control : all-answers (two-zeros >>=ᵀ λ _ → ret 5) ≡ 5 ∷ 5 ∷ []
control = refl

wrong : all-answers (two-zeros >>=ᵀ λ _ → ret 5) ≡ 5 ∷ []
wrong = refl
