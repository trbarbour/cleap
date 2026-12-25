{-# OPTIONS --safe --cubical-compatible #-}

-- A join that stops at a cut on the left isn't the strict one, though its status is.
-- The accepted twins are `twin` and CA11B.Controls.hasty-status.
-- expect: UnequalTerms
-- because: xs != xs ++ p .answers of type List A
module CA11B.HastyCut where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Postponed using (postpone)
open import CA11B.Strict
open import CA11B.Controls

twin : {A : Set} (o p : Outcome A) → postpone o p ≡ strictly o p
twin o p = refl

hasty-same : {A : Set} (xs : List A) (p : Outcome A) → hasty (outcome xs cut) p ≡ strictly (outcome xs cut) p
hasty-same xs p = refl
