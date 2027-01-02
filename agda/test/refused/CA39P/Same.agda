{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. The same empty answer can have a different status.
-- expect: UnequalTerms
-- because: exhausted != cut of type Status
module CA39P.Same where

open import Kics.Base
open import Kics.Runtime using (Status; exhausted; cut)
open import CA39P.Controls

neighbour : empty-at 3 a ≡ empty-at 3 d
neighbour = refl

refused : empty-at 2 a ≡ empty-at 2 d
refused = refl
