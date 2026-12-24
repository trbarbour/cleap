{-# OPTIONS --safe --cubical-compatible #-}

-- The empty cut lists nothing, and that is no proof of absence.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11A.AbsentAfterCut where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut)
open import Meaning.Demand
open import CA10A.Answers

accepted : {e : Exp ∅ nat} → Answers {nat} e (outcome [] exhausted) → _yields_ {nat} e 0 → ⊥
accepted a = absent a tt 0 λ ()

refused : {e : Exp ∅ nat} → Answers {nat} e (outcome [] cut) → _yields_ {nat} e 0 → ⊥
refused a = absent a tt 0 λ ()
