{-# OPTIONS --safe --cubical-compatible #-}

-- One unit of fuel too few: the search was cut, so nothing follows about the pairs that it didn't return.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10F.AbsentFromCut where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import Kics.Runtime using (answers)
open import Meaning.Demand using (_yields_)
open import Search.Certificate using (complete)
open import CA10F.Workload
open import CA10F.Linked

accepted : {v : Nat × Nat} → v ∈ answers (result full 2 3) ≅ _yields_ {type full} (source-of full 2) v
accepted = complete (certified full 2 3) tt

refused : {v : Nat × Nat} → v ∈ answers (result full 2 2) ≅ _yields_ {type full} (source-of full 2) v
refused = complete (certified full 2 2) tt
