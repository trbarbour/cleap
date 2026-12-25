{-# OPTIONS --safe --cubical-compatible #-}

-- The proof that the answer is proper excludes separated ends with nothing between.
-- expect: UnequalTerms
-- because: has type Proper (ends 1)
module CA14D.EndsAreNeighbours where

open import Kics.Base
open import CA14D.Solver

accepted : Proper (ends 2)
accepted = tt

refused : Proper (ends 1)
refused = tt
