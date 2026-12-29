{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A: the program with two units of connector, offered as a translation of `joined`.
-- expect: UnequalTerms
-- because: Kics.Examples.upToᴸ
module CA33A.ChangedConnector where

open import Kics.Base
open import Kics.Runtime using (left)
open import Link.Places using (Translates)
open import Meaning.Demand using (∅; nat; _⊗_)
open import Search.Programs using (numᴸ)
open import CA31A.Stock using (joinedᴸ; heavyᴸ)
open import CA33A.Linked

accepted : (t b c : Nat) → Translates {∅} {nat ⊗ nat} (source-of t b c) (λ s → joinedᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c))
accepted = translated

refused : (t b c : Nat) → Translates {∅} {nat ⊗ nat} (source-of t b c) (λ s → heavyᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c))
refused = translated
