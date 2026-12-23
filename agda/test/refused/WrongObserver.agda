{-# OPTIONS --safe --cubical-compatible #-}

-- An observer of the right type that swaps the fields.
-- expect: GenericDocError
-- because: swaps-fields is not what is generated for Pair
module WrongObserver where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

open import Meaning.Demand using (nat; _⊗_)
open import Link.Faults using (swaps-fields)

forged : Registry
forged = registry
  (type-link (quote Pair) (quote Pairᴸ) (nat ⊗ nat) ((quote pair , quote pairᴸ) ∷ []) (quote choiceᴾ) (quote failᴾ) (quote swaps-fields)
   ∷ Registry.types R-Nat) []

unquoteDecl aᴸ aᴱ R = certify forged (quote coin) aᴸ aᴱ R
