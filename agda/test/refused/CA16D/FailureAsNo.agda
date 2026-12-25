{-# OPTIONS --safe --cubical-compatible #-}

-- A list that fails gives no answer to the question. It isn't the answer no.
-- expect: UnequalTerms
-- because: [] != said-no ∷ [] of type List (Maybe (Maybe Nat))
module CA16D.FailureAsNo where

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

control : everything (asks 0 first-of failˡ) ≡ finds (said-no ∷ [])
control = refl

wrong : everything (asks 1 first-of failˡ) ≡ finds (said-no ∷ [])
wrong = refl
