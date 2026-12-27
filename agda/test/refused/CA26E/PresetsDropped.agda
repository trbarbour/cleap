{-# OPTIONS --safe --cubical-compatible #-}

-- The links alone don't say which bit was decided.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA26E.PresetsDropped where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA20C.Controls using (x)
open import CA26E.Controls
open import CA26E.Linked

accepted : size (without-presets 3 xyx []) ≡ size (solved-by-links 3 [] xyx [])
accepted = refl

refused : size (without-presets 3 xyx []) ≡ size (solved-by-links 3 ((x , true) ∷ []) xyx [])
refused = refl
