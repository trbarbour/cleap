{-# OPTIONS --safe --cubical-compatible #-}

-- Both components show the unknown. If each one gets its own, the caller loses that they are equal.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA15D.HiddenTooEarly where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Listed
open import CA15D.Controls

accepted : surely (run twice) (first ≐ second) ≡ true
accepted = refl

refused : surely (run twice and-then λ a → just (hidden-early a)) (first ≐ second) ≡ true
refused = refl
