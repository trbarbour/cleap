{-# OPTIONS --safe --cubical-compatible #-}

-- The two ways bind the same places only if no key was decided before.
-- expect: UnequalTerms
-- because: 8 != 6 of type Nat
module CA29C.SamePlaces where

open import Kics.Base
open import CA19B.Told using (told)
open import CA27D.Index using (indexed)
open import CA29C.Controls

accepted : places (told 4 [] two-ones) ≡ places (indexed 4 [] two-ones)
accepted = refl

refused : places (told 4 ((one , true) ∷ []) two-ones) ≡ places (indexed 4 ((one , true) ∷ []) two-ones)
refused = refl
