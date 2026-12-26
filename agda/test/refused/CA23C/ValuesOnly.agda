{-# OPTIONS --safe --cubical-compatible #-}

-- The same next answer in two places, for a reader who learns where answers come from.
-- expect: UnequalTerms
-- because: [] != true ∷ []
module CA23C.ValuesOnly where

open import Kics.Base
open import CA23C.Trace
open import CA23C.Origins using (labelled)
open import CA23C.Controls using (place; sevens)

accepted : trace 1 (place sevens 1) ≡ trace 1 (place sevens 3)
accepted = refl

refused : trace 1 (place (labelled [] sevens) 1) ≡ trace 1 (place (labelled [] sevens) 3)
refused = refl
