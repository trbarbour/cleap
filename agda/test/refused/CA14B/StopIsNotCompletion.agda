{-# OPTIONS --safe --cubical-compatible #-}

-- The run was stopped with one of two equal answers. The theorem about completed runs doesn't apply to it.
-- expect: UnequalTerms
-- because: stopped != (completed exhausted)
module CA14B.StopIsNotCompletion where

open import Kics.Base
open import Kics.Runtime
open import CA14B.Policy
open import CA14B.Loop
open import CA14B.Correct
open import CA14B.Controls

accepted : outcome (given (consume (steady 0) 1 [] twins)) exhausted ≡ search 1 [] twins
accepted = at-completion (steady 0) 1 [] twins refl

refused : outcome (given (consume first 1 [] twins)) exhausted ≡ search 1 [] twins
refused = at-completion first 1 [] twins refl
