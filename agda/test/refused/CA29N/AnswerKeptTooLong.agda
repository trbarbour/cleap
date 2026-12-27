{-# OPTIONS --safe --cubical-compatible #-}

-- The way back keeps the answer for the decision that it leaves.
-- expect: UnequalTerms
-- because: Σ Bool (λ _ → Answers []) !=< ⊤
module CA29N.AnswerKeptTooLong where

open import Kics.Base
open import Kics.Runtime
open import CA28M.Controls using (a ; b)
open import CA29N.Kept

accepted : Answers ((b , true) ∷ (a , true) ∷ []) → Answers ((a , true) ∷ [])
accepted = λ (c , cs) → cs

refused : Answers ((b , true) ∷ (a , true) ∷ []) → Answers ((a , true) ∷ [])
refused = λ (c , cs) → c , cs
