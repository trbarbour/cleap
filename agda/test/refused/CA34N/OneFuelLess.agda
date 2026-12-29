{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N: a place that was written for a fuel of 10^9 - 1 is said to go on with one of 10^9.
-- expect: UnequalTerms
-- because: other-run != inr rest-of-fork of type
module CA34N.OneFuelLess where

open import Kics.Base
open import CA34N.Controls

neighbour : from-one billion (one-text billion no-given) ≡ inr rest-of-fork
neighbour = refl

claim : from-one billion (one-text 999999999 no-given) ≡ inr rest-of-fork
claim = refl
