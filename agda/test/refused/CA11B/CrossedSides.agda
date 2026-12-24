{-# OPTIONS --safe --cubical-compatible #-}

-- With the sides exchanged the status and the number of answers are right, and the
-- order isn't. The accepted twins are `twin` and CA11B.Controls.crossed-status.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA11B.CrossedSides where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Postponed using (postpone)
open import CA11B.Strict
open import CA11B.Controls

zero-first one-second : Outcome Nat
zero-first = outcome (0 ∷ []) exhausted
one-second = outcome (1 ∷ []) exhausted

twin : postpone zero-first one-second ≡ strictly zero-first one-second
twin = refl

crossed-same : crossed zero-first one-second ≡ strictly zero-first one-second
crossed-same = refl
