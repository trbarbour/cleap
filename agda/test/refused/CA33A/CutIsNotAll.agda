{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A: "nothing else is yielded", from a search that was cut.
-- expect: UnequalTerms
-- because: ⊥
module CA33A.CutIsNotAll where

open import Kics.Base
open import Kics.Bag using (_≅_; from)
open import Kics.Runtime
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate
open import CA33A.Linked

-- With six questions the search ends, and with five it doesn't.
accepted : {v : Nat × Nat} → _yields_ {nat ⊗ nat} (source-of 3 4 2) v → v ∈ ((3 , 0) ∷ [])
accepted = from (complete (certified 3 4 2 6) tt)

refused : {v : Nat × Nat} → _yields_ {nat ⊗ nat} (source-of 3 4 2) v → v ∈ ((3 , 0) ∷ [])
refused = from (complete (certified 3 4 2 5) tt)
