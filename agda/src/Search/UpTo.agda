{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8, the proof in the core: a certificate for every query of
-- Search.Programs, so for `upTo` at every number, and for every fuel. `translated`
-- relates the source expression to the very program that runs.
module Search.UpTo where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples hiding (one)
open import Link.Places
open import Link.Translate using (Tr; below)
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Programs
open import Search.Sources
open import Translated using (upToᵗ)

numᵗ : {Γ : Ctx} (n : Nat) (s : Supply) → Tr Γ nat (numᴱ n) (λ _ → numᴸ n) (below s)
numᵗ zero    s = zero⁺ s
numᵗ (suc n) s = suc⁺ s (numᵗ n (left s))

translated : (q : Query) → Translates {∅} (source-of q) (program q)
translated (up-to n) s = call⁺ s (one-arg⁺ (right s) (numᵗ n (left (right s)))) (upToᵗ (left s))
translated two-zeros   = derive [] links twoWayPair

translation-of : (q : Query) → Translation {type q} (source-of q) (tree q)
translation-of q = closed-correct (program q) (translated q [])

certified : (q : Query) (fuel : Nat) → Certificate {type q} (source-of q) (tree q) fuel (result q fuel)
certified q = certificate (tree q) (translation-of q)

-- At 2 both sides are the closed declaration `upToTwo`, as the registry has it.
_ : upToCall 2 ≡ upToTwoᴱ
_ = refl
_ : program (up-to 2) ≡ upToTwoᴸ
_ = refl
