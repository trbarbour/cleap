{-# OPTIONS --safe --cubical-compatible #-}

-- That each two blocks share a tuple doesn't mean that all three share one: x is 1, h is 1, and x and h differ. If they must be equal instead, all three share 11.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA28P.FromPairs where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (tuples)
open import CA28P.Three
open import CA28P.Controls

accepted : guessed (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≐ h ∷ [])) ≡ tuples (triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≐ h ∷ [])))
accepted = refl

refused : guessed (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ [])) ≡ tuples (triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ [])))
refused = refl
