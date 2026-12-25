{-# OPTIONS --safe --cubical-compatible #-}

-- A zero just outside the bound is no reason to read on.
-- expect: UnequalTerms
-- because: nothing != just (just 1) of type Maybe (Maybe Nat)
module CA16D.PastTheBound where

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

control : everything (asks 2 first-of justOutside) ≡ finds (just (just 1) ∷ [])
control = refl

wrong : everything (asks 1 first-of justOutside) ≡ finds (just (just 1) ∷ [])
wrong = refl
