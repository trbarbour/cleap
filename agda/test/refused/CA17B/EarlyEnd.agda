{-# OPTIONS --safe --cubical-compatible #-}

-- The client has every answer when the search says `exhausted`. In the middle of a raise
-- it doesn't say so, though nothing waits any more in the old sense.
-- expect: UnequalTerms
-- because: preparing != (over exhausted)
module CA17B.EarlyEnd where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11E.Controls using (sevens)
open import CA17B.Machine
open import CA17B.Asked

accepted : 7 ∈ (7 ∷ 8 ∷ 7 ∷ []) ≅ Derivation [] sevens 7
accepted = complete (λ g → g) 0 0 [] sevens ((3 , 100) ∷ (1 , 100) ∷ []) tt refl

refused : 7 ∈ [] ≅ Derivation [] sevens 7
refused = complete (λ g → g) 0 0 [] sevens ((3 , 2) ∷ []) tt refl
