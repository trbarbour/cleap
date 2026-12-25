{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E: a refuted subtree isn't an exhausted one. The report without its skipped
-- subtrees settled has another status than the reference.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA15E.StatusFromRefutation where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA15E.Prune
open import CA15E.Controls

accepted : finish 3 key 9 (go 9 0 impossible) ≡ reference-of 0 impossible
accepted = refl

wrong : outcome (found (go 9 0 impossible)) (walked (go 9 0 impossible)) ≡ reference-of 0 impossible
wrong = refl
