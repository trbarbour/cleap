{-# OPTIONS --safe --cubical-compatible #-}

-- The weights of the bits that are seen, without the hidden classes. That is enough only if none is hidden.
-- expect: UnequalTerms
-- because: 154 != 2 of type Nat
module CA29F.HiddenForgotten where

open import Kics.Base
open import CA13H.Language using (_is_)
open import CA24K.Controls using (b ; c)
open import CA27E.Controls using (one ; only-a)
open import CA29F.Controls

accepted : weighs only-a (b is true ∷ c is true ∷ []) (one true) ≡ just (only-fixed only-a (one true))
accepted = refl

refused : weighs only-a [] (one true) ≡ just (only-fixed only-a (one true))
refused = refl
