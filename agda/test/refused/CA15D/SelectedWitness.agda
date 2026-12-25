{-# OPTIONS --safe --cubical-compatible #-}

-- The one selected witness contradicts the constraint. The answer doesn't.
-- expect: UnequalTerms
-- because: != nothing of type Maybe (Answer 2)
module CA15D.SelectedWitness where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Listed
open import CA15D.Controls

accepted : second-true (run twice and-then λ a → just (witness a)) ≡ nothing
accepted = refl

refused : second-true (run twice) ≡ nothing
refused = refl
