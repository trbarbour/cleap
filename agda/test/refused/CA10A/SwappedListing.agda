{-# OPTIONS --safe --cubical-compatible #-}

-- Only the bijection swapped, with the reader kept: the two forward maps don't agree.
-- expect: MismatchedProjectionsError
-- because: The projections all and founded do not match
module CA10A.SwappedListing where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (outcome; exhausted)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import CA10A.Answers
open import CA10A.Controls

module _ {τ : Ty} {e : Exp ∅ τ} {w : Val τ} (a : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)) where

  accepted : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)
  accepted = record { founded = founded a ; once = once a ; all = all a ; agrees = agrees a }

  refused : Answers {τ} e (outcome (w ∷ w ∷ []) exhausted)
  refused = record { founded = founded a ; once = once a ; all = λ x {v} → all a x ∘≅ Twice.exchange a v ; agrees = agrees a }
