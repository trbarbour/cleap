{-# OPTIONS --safe --cubical-compatible #-}

-- The weight of the selected bit is taken for the class's. That is right only if the selected name isn't the opposite of the free one.
-- expect: UnequalTerms
-- because: 11 != 22 of type Nat
module CA29F.SignForgotten where

open import Kics.Base
open import CA13H.Language using (_≐_ ; _≢_)
open import CA24K.Controls using (a ; b)
open import CA27E.Controls using (one ; only-b)
open import CA29F.Controls

accepted : weighs only-b (a ≐ b ∷ []) (one true) ≡ just (by-shown true)
accepted = refl

refused : weighs only-b (a ≢ b ∷ []) (one true) ≡ just (by-shown true)
refused = refl
