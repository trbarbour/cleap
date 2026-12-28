{-# OPTIONS --safe --cubical-compatible #-}

-- A position that shows the negation, with its weights not turned.
-- expect: UnequalTerms
-- because: 31 != 29 of type Nat
module CA32G.NotTurned where

open import Kics.Base
open import CA13H.Language using (_≐_ ; _≢_)
open import CA27F.Controls using (x ; h ; two-of)
open import CA32G.Controls
open import CA32G.Product

accepted : product-mass (first-only , (7 , 5)) (two-of (x ≐ h ∷ [])) ≡ product-mass table (two-of (x ≢ h ∷ []))
accepted = refl

refused : product-mass table (two-of (x ≐ h ∷ [])) ≡ product-mass table (two-of (x ≢ h ∷ []))
refused = refl
