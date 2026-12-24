{-# OPTIONS --safe --cubical-compatible #-}

-- The swapped certificate doesn't read positions as the provider did.
-- expect: UnequalTerms
-- because: m != CA10A.Controls.Twice.turn a
module CA10A.SwappedFollows where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (outcome; exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val; _yields_)
open import CA10A.Answers
open import CA10A.Provider
open import CA10A.Controls

module _ {τ : Ty} {e : Exp ∅ τ} {w : Val τ} {D : Val τ → Set} (a : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted))
         (s : (v : Val τ) → _yields_ {τ} e v ≅ D v) (read : {v : Val τ} → v ∈ (w ∷ w ∷ []) → D v) (law : Follows a s read) where

  accepted : Follows a s read
  accepted m = law m

  refused : Follows (Twice.swapped a) s read
  refused m = law m
