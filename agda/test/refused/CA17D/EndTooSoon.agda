{-# OPTIONS --safe --cubical-compatible #-}

-- While a choice waits, a client can't conclude that it has every answer.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA17D.EndTooSoon where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11E.Controls using (sevens)
open import CA14G.Controls using (constant)
import CA14G.Demand as D
open import CA17D.Client
open import CA17D.Machine

got : List (Nat × Nat) → List Nat
got qs = D.given (fst (requests constant qs (opening 0 0 sevens)))

accepted : {v : Nat} → v ∈ got ((9 , 100) ∷ []) ≅ Derivation [] sevens v
accepted = complete constant 0 0 sevens ((9 , 100) ∷ []) tt (tt , tt)

refused : {v : Nat} → v ∈ got ((1 , 100) ∷ []) ≅ Derivation [] sevens v
refused = complete constant 0 0 sevens ((1 , 100) ∷ []) tt (tt , tt)
