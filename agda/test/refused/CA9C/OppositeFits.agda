{-# OPTIONS --safe --cubical-compatible #-}

-- An open choice fits either alternative, and the two alternatives don't fit each other.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA9C.OppositeFits where

open import Kics.Base
open import Kics.Runtime
open import CA9C.Partial

went : Bool → Decisions
went b = ([] , b) ∷ []

control : Compatible [] (went true) × Compatible (went false) (went false)
control = tt , tt

wrong : Compatible (went false) (went true)
wrong = tt
