{-# OPTIONS --safe --cubical-compatible #-}

-- The unknown that nobody sees can go for a caller that asks what is possible, not for one that counts.
-- expect: UnequalTerms
-- because: of type List (Val 2)
module CA15D.DroppedCompletion where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Listed
open import CA15D.Controls

accepted : (run unseen and-then λ a → just (one (drop a))) ≡ (run unseen and-then λ a → just (one a))
accepted = refl

refused : readout? (run unseen and-then λ a → just (drop a)) ≡ rows unseen
refused = refl
