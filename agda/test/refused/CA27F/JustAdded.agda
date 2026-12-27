{-# OPTIONS --safe --cubical-compatible #-}

-- Both blocks show 0 and 1. Together they show two tuples, not four. Adding is right for blocks that have nothing in common.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA27F.JustAdded where

open import Kics.Base
open import CA13H.Language using (_is_)
open import CA27F.Controls using (x ; h ; one-of)
open import CA27F.Union

accepted : tuples (one-of (x is true ∷ [])) + tuples (one-of (x is false ∷ [])) ≡ in-either (one-of (x is true ∷ [])) (one-of (x is false ∷ []))
accepted = refl

refused : tuples (one-of (h is true ∷ [])) + tuples (one-of (h is false ∷ [])) ≡ in-either (one-of (h is true ∷ [])) (one-of (h is false ∷ []))
refused = refl
