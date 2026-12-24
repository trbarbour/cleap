{-# OPTIONS --safe --cubical-compatible #-}

-- At one price the answers come from the left.
-- expect: UnequalTerms
-- because: 8 != 7
module CA12A.TieFromTheRight where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA11E.Controls using (sevens)

accepted : answers (ranked 2 [] sevens) ≡ 7 ∷ 8 ∷ 7 ∷ []
accepted = refl

refused : answers (ranked 2 [] sevens) ≡ 7 ∷ 7 ∷ 8 ∷ []
refused = refl
