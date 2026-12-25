{-# OPTIONS --safe --cubical-compatible #-}

-- The search finds one occurrence for each derivation, also if the answer hides what was drawn.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA13H.ModelsAreNoOccurrences where

open import Kics.Base
open import Kics.Runtime
open import CA13H.Occurrences

accepted : search 2 [] draws-one ≡ found-by (false ∷ true ∷ [])
accepted = refl

refused : search 2 [] draws-hidden ≡ found-by (false ∷ true ∷ [])
refused = refl
