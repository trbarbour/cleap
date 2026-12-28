{-# OPTIONS --safe --cubical-compatible #-}

-- A text without its last symbol. All of its numbers but the last one could still be read.
-- expect: UnequalTerms
-- because: nothing != just
module CA32I.CutOff where

open import Kics.Base
open import CA22B.Text using (Symbol ; write)
open import CA32I.Controls
open import CA32I.Saved

shorter : List Symbol → List Symbol
shorter []           = []
shorter (_ ∷ [])     = []
shorter (c ∷ d ∷ cs) = c ∷ shorter (d ∷ cs)

accepted : decode (write by-hand) ≡ just (saved 1 free last-slip)
accepted = refl

refused : decode (shorter (write by-hand)) ≡ just (saved 1 free last-slip)
refused = refl
