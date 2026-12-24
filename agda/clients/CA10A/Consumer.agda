{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, a small client that runs. It is given two certified outcomes of one
-- source program and says, for each answer of the first, at which position of the
-- second that very occurrence stands. It imports no provider, and it can't tell them
-- apart by anything but their answers and readers.
module CA10A.Consumer where

open import Kics.Base
open import Kics.Runtime using (Outcome; answers; status; Status; exhausted; cut; Exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import CA10A.Answers

record Provided {τ : Ty} (e : Exp ∅ τ) : Set where
  constructor provided
  field
    result   : Outcome (Val τ)
    evidence : Answers {τ} e result
open Provided public

-- Positions as numbers, from 0 at the front, whatever the values are.
index : {A : Set} {v : A} (vs : List A) → v ∈ vs → Nat
index (w ∷ ws) (inl _) = zero
index (w ∷ ws) (inr m) = suc (index ws m)

each-position : {A B : Set} (vs : List A) → ({v : A} → v ∈ vs → B) → List B
each-position []       f = []
each-position (v ∷ vs) f = f {v} (inl refl) ∷ each-position vs λ m → f (inr m)

private
  finished? : (s : Status) → Maybe (Exhausted s)
  finished? exhausted = just tt
  finished? cut       = nothing

-- `nothing` if the second one was cut: its list may lack the occurrence.
places : {τ : Ty} {e : Exp ∅ τ} → Provided {τ} e → Provided {τ} e → Maybe (List Nat)
places p q with finished? (status (result q))
... | nothing = nothing
... | just y  = just (each-position (answers (result p)) λ m → index (answers (result q)) (part-of (evidence p) (evidence q) y m))
