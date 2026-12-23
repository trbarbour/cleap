{-# OPTIONS --safe --cubical-compatible #-}

-- The contract of TASK-CA1 and the three cases of doc/REVIEW-CA0-CA1.md, on the
-- source side. Nothing here knows of trees, supplies or search. The programs are
-- written by hand. That they are the ones in Kics.Examples is the reader's
-- judgement until CA3 takes them from the declarations.
module Meaning.Contract where

open import Kics.Base
open import Kics.Bag
open import Meaning.Demand
open import Meaning.Answers

private
  x₀ : ∀ {Γ σ} → Exp (Γ ▸ σ) σ
  x₀ = var here
  x₁ : ∀ {Γ σ τ} → Exp (Γ ▸ σ ▸ τ) σ
  x₁ = var (there here)

#_ : ∀ {Γ} → Nat → Exp Γ nat
# zero  = zeroᵉ
# suc n = sucᵉ (# n)

------------------------------------------------------------------------
-- Definitions, as in Kics.Examples

plus : Exp (∅ ▸ nat ▸ nat) nat
plus = rec x₁ x₀ (sucᵉ x₀)

infixl 6 _+ᵉ_
_+ᵉ_ : ∀ {Γ} → Exp Γ nat → Exp Γ nat → Exp Γ nat
a +ᵉ b = call plus (ε ▹ a ▹ b)

double one-of twice upTo : Exp (∅ ▸ nat) nat
double = x₀ +ᵉ x₀
one-of = # 1
twice  = rec x₀ zeroᵉ (sucᵉ (sucᵉ x₀))
upTo   = rec x₀ zeroᵉ (sucᵉ x₁ ⁇ᵉ x₀)

coin : ∀ {Γ} → Exp Γ nat
coin = # 0 ⁇ᵉ # 1

------------------------------------------------------------------------
-- The contract

sharedCoin freshCoins ignoredCoin ignoredFailure unusedFailure : Exp ∅ nat
sharedCoin     = bindᵉ coin (x₀ +ᵉ x₀)
freshCoins     = coin +ᵉ coin
ignoredCoin    = call one-of (ε ▹ coin)
ignoredFailure = call one-of (ε ▹ failᵉ)
unusedFailure  = bindᵉ {σ = nat} failᵉ (# 1)

sharedPair freshPair twoWayPair : Exp ∅ (nat ⊗ nat)
sharedPair = bindᵉ coin (pairᵉ x₀ x₀)
freshPair  = pairᵉ coin coin
twoWayPair = bindᵉ (# 0 ⁇ᵉ # 0) (pairᵉ x₀ x₀)

coin-ok : results coin ≡ 0 ∷ 1 ∷ []
coin-ok = refl

shared-ok : results sharedCoin ≡ 0 ∷ 2 ∷ []
shared-ok = refl

fresh-ok : results freshCoins ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ []
fresh-ok = refl

ignored-coin-ok : results ignoredCoin ≡ 1 ∷ []
ignored-coin-ok = refl

ignored-failure-ok : results ignoredFailure ≡ 1 ∷ []
ignored-failure-ok = refl

shared-pair-ok : results sharedPair ≡ (0 , 0) ∷ (1 , 1) ∷ []
shared-pair-ok = refl

-- A binding is not strict.
unused-failure-ok : results unusedFailure ≡ 1 ∷ []
unused-failure-ok = refl

-- Two evaluations, which either field alone would not show.
fresh-pair-ok : results freshPair ≡ (0 , 0) ∷ (0 , 1) ∷ (1 , 0) ∷ (1 , 1) ∷ []
fresh-pair-ok = refl

-- Two derivations of one answer, neither merged nor multiplied.
two-ways-ok : results twoWayPair ≡ (0 , 0) ∷ (0 , 0) ∷ []
two-ways-ok = refl

------------------------------------------------------------------------
-- Recursion, demand inside a value, and failure

double-ok : results (call double (ε ▹ coin)) ≡ 0 ∷ 2 ∷ []
double-ok = refl

twice-ok : results (call twice (ε ▹ coin)) ≡ 0 ∷ 2 ∷ []
twice-ok = refl

upTo-ok : results (call upTo (ε ▹ # 3)) ≡ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []
upTo-ok = refl

-- One successor is demanded and what is under it is not: the choice there does
-- not count, and the failure there does not fail.
isZero : Exp (∅ ▸ nat) nat
isZero = rec x₀ (# 1) (# 0)

inside-ok : results (call isZero (ε ▹ sucᵉ coin)) ≡ 0 ∷ []
inside-ok = refl

inside-failure-ok : results (call isZero (ε ▹ sucᵉ failᵉ)) ≡ 0 ∷ []
inside-failure-ok = refl

failed-sum-ok : results (coin +ᵉ failᵉ) ≡ []
failed-sum-ok = refl

-- So the judgement itself has no derivation: absence in the source.
failed-sum-absent : (v : Nat) → coin +ᵉ failᵉ yields v → ⊥
failed-sum-absent v d = from (results≅ (coin +ᵉ failᵉ) v) d
