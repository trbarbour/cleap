{-# OPTIONS --safe --cubical-compatible #-}

-- An exact enumeration can't be had from a run that was cut. Soundness can.
-- expect: UnequalTerms
-- because: ⊤ !=<
module ExactFromCut where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (nat; _yields_)
open import Search.Certificate
open import Search.Programs
open import Search.Sources
open import Search.UpTo

accepted : {v : Nat} → v ∈ answers (result (up-to 2) 2) ≅ _yields_ {nat} (upToCall 2) v
accepted = complete (certified (up-to 2) 2) tt

accepted-on-a-cut : {v : Nat} → v ∈ answers (result (up-to 2) 1) → _yields_ {nat} (upToCall 2) v
accepted-on-a-cut = source (certified (up-to 2) 1)

refused : {v : Nat} → v ∈ answers (result (up-to 2) 1) ≅ _yields_ {nat} (upToCall 2) v
refused = complete (certified (up-to 2) 1) tt
