{-# OPTIONS --safe --cubical-compatible #-}

-- The client has every answer when nothing is left. Here the round is over and a choice waits.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA14G.StillWaiting where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11E.Controls using (sevens)
open import CA14G.Demand

accepted : 7 ∈ (7 ∷ 8 ∷ 7 ∷ []) ≅ Derivation [] sevens 7
accepted = complete (λ g → g) 0 0 [] sevens ((3 , 100) ∷ []) tt (tt , tt)

refused : 7 ∈ (7 ∷ []) ≅ Derivation [] sevens 7
refused = complete (λ g → g) 0 0 [] sevens ((2 , 4) ∷ []) tt (tt , tt)
