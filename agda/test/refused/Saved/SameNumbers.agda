{-# OPTIONS --safe --cubical-compatible #-}

-- Two queries with the same numbers. Then a text of one would open the other.
-- expect: UnequalTerms
-- because: false != true of type Bool
module Saved.SameNumbers where

open import Kics.Base

numbers alike : Bool → List Nat
numbers false = 0 ∷ []
numbers true  = 1 ∷ []
alike _ = 0 ∷ []

query : List Nat → Maybe Bool
query (0 ∷ []) = just false
query (1 ∷ []) = just true
query _        = nothing

accepted : (q : Bool) → query (numbers q) ≡ just q
accepted false = refl
accepted true  = refl

refused : (q : Bool) → query (alike q) ≡ just q
refused false = refl
refused true  = refl
