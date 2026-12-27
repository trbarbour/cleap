{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29A: a program that gives the callee the arguments' part of the supply. A generated
-- call gives it the left part. `CA29A.Controls` shows what a shared place can cost.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA29A.WrongSupply where

open import Kics.Base
open import Kics.Runtime
open import Link.Places using (Translates)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA19F.Queries using (bundleᴸ)
open import CA29A.Clients

accepted : (b t c : Nat) → Translates (Bundle.source-of b t c) (λ s → bundleᴸ (left s) (numᴸ b) (numᴸ t) (numᴸ c))
accepted = Bundle.translated bundleᵗ

wrong : (b t c : Nat) → Translates (Bundle.source-of b t c) (λ s → bundleᴸ (right s) (numᴸ b) (numᴸ t) (numᴸ c))
wrong = Bundle.translated bundleᵗ
