{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: a refusal's evidence is asked for where there are names.
-- expect: UnequalTerms
-- because: != no-route of type Route
module CA37A.NoEvidence where

open import Kics.Base
open import CA35B.Language
open import CA36A.Select using (Refusal)
open import CA37A.Caller
open import CA37A.Select

accepted : Refusal (not-both 1 0 ∷ not-both 2 2 ∷ []) 2
accepted = refusal-of _ 2 refl

refused : Refusal (x-differs 1 ∷ []) 2
refused = refusal-of (x-differs 1 ∷ []) 2 refl
