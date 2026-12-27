{-# OPTIONS --safe --cubical-compatible #-}

-- a is the opposite of the selected b, and not its copy.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA27E.SignForgotten where

open import Kics.Base
open import CA13H.Language using (_≐_ ; _≢_)
open import CA24K.Controls using (a ; b)
open import CA27E.Controls
open import CA27E.Extend

accepted : rows-with 3 1 only-b (a ≐ b ∷ []) (one true) ≡ row true true false ∷ row true true true ∷ []
accepted = refl

refused : rows-with 3 1 only-b (a ≢ b ∷ []) (one true) ≡ row true true false ∷ row true true true ∷ []
refused = refl
