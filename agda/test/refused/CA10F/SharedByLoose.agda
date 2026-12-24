{-# OPTIONS --safe --cubical-compatible #-}

-- The program with a second draw for the bound doesn't translate the source with one shared draw.
-- expect: UnequalTerms
-- because: Translates triangleᴱ looseᴸ
module CA10F.SharedByLoose where

open import Link.Places using (Translates)
open import Meaning.Demand using (∅; _▸_; nat; _⊗_)
open import CA10F.Workload
open import CA10F.Linked

accepted : Translates {∅ ▸ nat} {nat ⊗ nat} triangleᴱ triangleᴸ
accepted = triangleᵗ

refused : Translates {∅ ▸ nat} {nat ⊗ nat} triangleᴱ looseᴸ
refused = triangleᵗ
