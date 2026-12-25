{-# OPTIONS --safe --cubical-compatible #-}

-- To start again after each yes isn't the program: it has both heads for both routes.
-- expect: UnequalTerms
-- because: just (just zero) ∷
module CA16D.RestartOnce where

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

control : answers (everything (asks 2 first-of sharedHead)) ≡ just (just 0) ∷ just (just 1) ∷ []
control = refl

wrong : again 2 first-of sharedHead ≡ just (just 0) ∷ just (just 1) ∷ []
wrong = refl
