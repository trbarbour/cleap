{-# OPTIONS --safe --cubical-compatible #-}

-- Dropping the second field of each completed pair isn't the same as never looking at it: 2 comes three times.
-- expect: UnequalTerms
-- because: 2 != 1
module CA10F.MappedIsLazy where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload

accepted : result lazy-first 2 3 ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
accepted = refl

refused : mapped-result 2 3 ≡ outcome (2 ∷ 1 ∷ 0 ∷ []) exhausted
refused = refl
