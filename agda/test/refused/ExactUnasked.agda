{-# OPTIONS --safe --cubical-compatible #-}

-- With a fuel that isn't known, exhaustion has to be shown; it isn't assumed.
-- expect: UnequalTerms
-- because: ⊤ !=<
module ExactUnasked where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (nat; _yields_)
open import Search.Certificate
open import Search.Programs
open import Search.Sources
open import Search.UpTo

accepted : (n fuel : Nat) → Exhausted (status (result (up-to n) fuel)) → {v : Nat} → v ∈ answers (result (up-to n) fuel) ≅ _yields_ {nat} (upToCall n) v
accepted n fuel x = complete (certified (up-to n) fuel) x

refused : (n fuel : Nat) → {v : Nat} → v ∈ answers (result (up-to n) fuel) ≅ _yields_ {nat} (upToCall n) v
refused n fuel = complete (certified (up-to n) fuel) tt
