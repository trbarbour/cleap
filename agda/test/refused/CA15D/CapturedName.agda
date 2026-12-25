{-# OPTIONS --safe --cubical-compatible #-}

-- The new unknown is taken for that of the answer, which has the same name in its own context.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA15D.CapturedName where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Listed
open import CA15D.Controls

accepted : readout? (then (run one-open) adds) ≡ rows-then one-open adds
accepted = refl

refused : readout? (run one-open and-then λ a → just (by-name (pair old new) a)) ≡ rows-then one-open adds
refused = refl
