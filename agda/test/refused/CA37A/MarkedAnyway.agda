{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A: the exclusion is there twice. One copy is taken out, and its pair is marked although the other
-- copy still excludes it.
-- expect: UnequalTerms
-- because: != nothing of type Maybe
module CA37A.MarkedAnyway where

open import Kics.Base
open import CA35B.Language
open import CA37A.Select
open import CA37A.Table

twice : Request
twice = not-both 1 1 ∷ not-both 1 1 ∷ []

accepted : candidate twice 2 (table (meant twice) 2) 1 1 (meant (not-both 1 1 ∷ []) 1 1) ≡ nothing
accepted = refl

refused : candidate twice 2 (table (meant twice) 2) 1 1 true ≡ nothing
refused = refl
