{-# OPTIONS --safe --cubical-compatible #-}

-- Two records that would each fit in four places are said to be alive together there.
-- expect: UnequalTerms
-- because: given-up 1 != made 2 of type Event ⊥
module CA27M.BothAlive where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Account
open import CA27M.Controls
open import CA27M.Live hiding (refused)

accepted : notes (of 5) ≡ made 3 ∷ made 2 ∷ released 2 ∷ released 3 ∷ []
accepted = refl

refused : notes (of 4) ≡ made 3 ∷ made 2 ∷ released 2 ∷ released 3 ∷ []
refused = refl
