{-# OPTIONS --safe --cubical-compatible #-}

-- The first element reads the head, so a failed head has no answer.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA13G.FailedFirst where

open import Kics.Base
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Cases

control : failedTail ⇓ˡ firstᵖ (just 1)
control = tt , tt

wrong : failedBoth ⇓ˡ firstᵖ (just 1)
wrong = tt , tt
