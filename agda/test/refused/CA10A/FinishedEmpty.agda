{-# OPTIONS --safe --cubical-compatible #-}

-- The empty list certifies itself after a cut, and not as a finished run.
-- expect: ShouldBeEmpty
-- because: Exhausted exhausted should be empty
module CA10A.FinishedEmpty where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut)
open import Meaning.Demand using (Ty; Exp; ∅; Val)
open import CA10A.Answers

accepted : {τ : Ty} (e : Exp ∅ τ) → Answers {τ} e (outcome [] cut)
accepted e = record { founded = λ () ; once = λ () ; all = λ () ; agrees = λ () }

refused : {τ : Ty} (e : Exp ∅ τ) → Answers {τ} e (outcome [] exhausted)
refused e = record { founded = λ () ; once = λ () ; all = λ () ; agrees = λ () }
