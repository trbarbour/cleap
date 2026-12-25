{-# OPTIONS --safe --cubical-compatible #-}

-- The rounds are those of the tree that the seed builds, with its names. Here the seed builds the choice under another name.
-- expect: UnequalTerms
-- because: 1 != 2
module CA17C.OtherSeed where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Rounds using (expected)
open import CA17C.Agreement
open import CA17C.Controls
open import CA17C.Switch

accepted : rounds query decided-before 0 2 (start query decided-before 0 a) ≡ search 0 decided-before (query a) ∷ expected decided-before (query a) 0 (0 ∷ [])
accepted = as-expected query decided-before a 0 0 1

refused : rounds query decided-before 0 2 (start query decided-before 0 a) ≡ search 0 decided-before (query a) ∷ expected decided-before (query a) 0 (0 ∷ [])
refused = as-expected query decided-before c 0 0 1
