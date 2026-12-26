{-# OPTIONS --safe --cubical-compatible #-}

-- Only the decided bits are told. Two positions of an open key are then free from each other.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA26E.LinksDropped where

open import Kics.Base
open import CA20C.Controls using (x)
open import CA26E.Controls
open import CA26E.Linked

accepted : without-links 3 ((x , true) ∷ []) xyx [] ≡ solved-by-links 3 ((x , true) ∷ []) xyx []
accepted = refl

refused : without-links 3 [] xyx [] ≡ solved-by-links 3 [] xyx []
refused = refl
