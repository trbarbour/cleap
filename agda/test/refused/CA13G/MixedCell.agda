{-# OPTIONS --safe --cubical-compatible #-}

-- One selected cell, observed twice, can't be two cells.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA13G.MixedCell where

open import Kics.Base
open import Kics.Runtime
open import CA13G.Observe
open import CA13G.Twice
open import CA13G.Cases

control : Derivation [] (shared first-of first-of openCell (just 1) (just 1)) (just 1 , just 1)
control = inr refl

wrong : Derivation [] (shared first-of first-of openCell (just 0) (just 1)) (just 0 , just 1)
wrong = inl refl
