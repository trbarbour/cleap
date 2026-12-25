{-# OPTIONS --safe --cubical-compatible #-}

-- Each side of a choice has its own decision. With the left one's, the second answer would be 2.
-- expect: UnequalTerms
-- because: 3 != 2
module CA12A.SiblingDecision where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA11E.Controls using (again)

accepted : answers (ranked 1 [] again) ≡ 0 ∷ 3 ∷ []
accepted = refl

refused : answers (ranked 1 [] again) ≡ 0 ∷ 2 ∷ []
refused = refl
