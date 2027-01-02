{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: too-long != malformed
module CA39O.Short where

open import Kics.Base
open import CA38O.Check
open import CA39O.Stream

neighbour : finish 0 (feed 0 (start 1) (32 ∷ [])) ≡ malformed
neighbour = refl

wrong-order : finish 0 (feed 0 (start 0) (32 ∷ [])) ≡ malformed
wrong-order = refl
