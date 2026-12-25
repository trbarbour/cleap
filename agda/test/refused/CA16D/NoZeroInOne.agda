{-# OPTIONS --safe --cubical-compatible #-}

-- The first element 1 belongs to the list that has no zero, so it never follows a yes.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA16D.NoZeroInOne where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Observe
open import CA13G.Correspond using (listᴸ)
open import CA13G.Boundary
open import CA13G.Cases using (finds; stop; _and_)
open import CA16D.State
open import CA16D.ReadOn
open import CA16D.Source
open import CA16D.Restart
open import CA16D.Cases

control : Derivation [] (asks 1 first-of zeroOrOne) (just (just 0))
control = inl refl

wrong : Derivation [] (asks 1 first-of zeroOrOne) (just (just 1))
wrong = inl refl
