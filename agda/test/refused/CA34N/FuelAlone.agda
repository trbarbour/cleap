{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N: the same fuel is said to be enough, although the text has a first decision that the request hasn't.
-- expect: UnequalTerms
-- because: other-run != inr rest-of-fork of type
module CA34N.FuelAlone where

open import Kics.Base
open import CA34N.Controls

neighbour : from-one billion (one-text billion no-given) ≡ inr rest-of-fork
neighbour = refl

claim : from-one billion (one-text billion (1 ∷ 1 ∷ 1 ∷ 0 ∷ [])) ≡ inr rest-of-fork
claim = refl
