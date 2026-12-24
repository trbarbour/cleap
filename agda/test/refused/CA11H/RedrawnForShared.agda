{-# OPTIONS --safe --cubical-compatible #-}

-- The program whose guard draws a count of its own doesn't translate the source whose guard tests the count that is returned.
-- expect: UnequalTerms
-- because: Translates changeᴱ redrawnᴸ
module CA11H.RedrawnForShared where

open import Link.Places using (Translates)
open import Meaning.Demand using (∅; _▸_; nat; _⊗_)
open import CA11H.Workload
open import CA11H.Linked

accepted : Translates {∅ ▸ nat ▸ nat ▸ nat} {nat ⊗ nat} changeᴱ changeᴸ
accepted = changeᵗ

refused : Translates {∅ ▸ nat ▸ nat ▸ nat} {nat ⊗ nat} changeᴱ redrawnᴸ
refused = changeᵗ
