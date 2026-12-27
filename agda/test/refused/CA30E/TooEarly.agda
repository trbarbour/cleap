{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E: a parent is a member that was placed before. The first one has none to name. So
-- the forest with the last block as parent of both others needs a plan that places it first.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA30E.TooEarly where

open import Kics.Base
open import CA30E.Plan

accepted : Plan 0 2
accepted = (inl tt , nothing) , (inl tt , just (inl tt)) , tt

refused : Plan 0 2
refused = (inl tt , just (inl tt)) , (inl tt , nothing) , tt
