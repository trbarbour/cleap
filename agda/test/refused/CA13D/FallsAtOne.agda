{-# OPTIONS --safe --cubical-compatible #-}

-- For a coin worth 2 the price doesn't fall from one solution to the next. For a coin worth 1 it can, from 3 to 2.
-- expect: UnequalTerms
-- because: due 0 2 1 2 1 ≤ due 0 2 1 2 2
module CA13D.FallsAtOne where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13D.Threshold

accepted : due 1 4 2 2 1 ≤ due 1 4 2 2 2
accepted = tt

refused : due 0 2 1 2 1 ≤ due 0 2 1 2 2
refused = tt
