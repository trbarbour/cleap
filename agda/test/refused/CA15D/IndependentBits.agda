{-# OPTIONS --safe --cubical-compatible #-}

-- Two private bits. What the caller says of one doesn't settle the other.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA15D.IndependentBits where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Listed
open import CA15D.Controls

accepted : surely (second-true (run twice)) (first is true) ≡ true
accepted = refl

refused : surely (second-true (run apart)) (first is true) ≡ true
refused = refl
