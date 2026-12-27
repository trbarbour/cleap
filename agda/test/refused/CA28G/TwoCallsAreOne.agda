{-# OPTIONS --safe --cubical-compatible #-}

-- The definition that is written with two calls has an addition for each of them.
-- expect: UnequalTerms
-- because: 7 != 3 of type Nat
module CA28G.TwoCallsAreOne where

open import Kics.Base
open import CA28G.Once

accepted : additions-power-of 3 ≡ 3
accepted = refl

refused : additions-two-calls 3 ≡ 3
refused = refl
