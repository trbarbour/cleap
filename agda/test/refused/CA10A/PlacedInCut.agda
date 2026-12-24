{-# OPTIONS --safe --cubical-compatible #-}

-- An answer has no place promised in a list that was cut.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10A.PlacedInCut where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut)
open import Meaning.Demand using (nat; Exp; ∅)
open import CA10A.Answers

module _ {e : Exp ∅ nat} {vs ws : List Nat} (a : Answers {nat} e (outcome vs cut)) where

  accepted : Answers {nat} e (outcome ws exhausted) → {v : Nat} → v ∈ vs → v ∈ ws
  accepted b = part-of a b tt

  refused : Answers {nat} e (outcome ws cut) → {v : Nat} → v ∈ vs → v ∈ ws
  refused b = part-of a b tt
