{-# OPTIONS --safe --cubical-compatible #-}

-- Ordinary source declarations and what the transformation GENERATES from them.
-- Everything introduced by `unquoteDecl` is generated. The two observations at
-- the end are handwritten.
module Kics.Examples where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Lift

------------------------------------------------------------------------
-- Source

data Pair : Set where
  pair : Nat → Nat → Pair

coin : Nat
coin = 0 ⁇ 1

double : Nat → Nat
double x = x + x

one : Nat → Nat
one _ = 1

sharedCoin freshCoins sharedByCall letCoin ignoredCoin ignoredFailure doubleRec contracted : Nat
sharedCoin     = bind x ⇐ coin inn (x + x)
freshCoins     = coin + fresh coin
sharedByCall   = double coin
letCoin        = let x = coin in x + x
ignoredCoin    = one coin
ignoredFailure = one failure

sharedPair : Pair
sharedPair = bind x ⇐ coin inn pair x x

-- Structural recursion that chooses at every step.
upTo : Nat → Nat
upTo zero    = 0
upTo (suc n) = suc n ⁇ upTo n

-- Structural recursion on an argument that is itself a choice.
twice : Nat → Nat
twice zero    = 0
twice (suc n) = suc (suc (twice n))

doubleRec = twice coin

-- Agda contracts the binder away; the generator puts it back.
contracted = bind x ⇐ coin inn double x

-- Two calls of one shape whose arguments are bound differently: no copy.
differentBinders : Nat → Nat
differentBinders n = upTo n + (bind z ⇐ 1 inn (upTo z + n))

upToThree : Nat
upToThree = upTo 3

-- The three cases of doc/REVIEW-CA0-CA1.md, section 2.
unusedFailure : Nat
unusedFailure = bind x ⇐ failure inn 1

freshPair twoWayPair : Pair
freshPair  = pair coin (fresh coin)
twoWayPair = bind x ⇐ (0 ⁇ 0) inn pair x x

failedSum : Nat
failedSum = coin + failure

------------------------------------------------------------------------
-- Generated data types

unquoteDecl data Natᴸ constructor zeroᴸ sucᴸ choiceᴺ failᴺ =
  liftData [] (quote Nat) Natᴸ (zeroᴸ ∷ sucᴸ ∷ []) choiceᴺ failᴺ

natᴸ : LiftedType
natᴸ = lifted-type (quote Nat) (quote Natᴸ)
  ((quote zero , quote zeroᴸ) ∷ (quote suc , quote sucᴸ) ∷ []) (quote choiceᴺ) (quote failᴺ)

unquoteDecl data Pairᴸ constructor pairᴸ choiceᴾ failᴾ =
  liftData (natᴸ ∷ []) (quote Pair) Pairᴸ (pairᴸ ∷ []) choiceᴾ failᴾ

pairTᴸ : LiftedType
pairTᴸ = lifted-type (quote Pair) (quote Pairᴸ) ((quote pair , quote pairᴸ) ∷ []) (quote choiceᴾ) (quote failᴾ)

------------------------------------------------------------------------
-- Generated functions

types₀ : List LiftedType
types₀ = natᴸ ∷ pairTᴸ ∷ []

unquoteDecl _+ᴸ_   = liftFun (env types₀ []) (quote _+_) _+ᴸ_
unquoteDecl coinᴸ  = liftFun (env types₀ []) (quote coin) coinᴸ
unquoteDecl oneᴸ   = liftFun (env types₀ []) (quote one) oneᴸ
unquoteDecl upToᴸ  = liftFun (env types₀ []) (quote upTo) upToᴸ
unquoteDecl twiceᴸ = liftFun (env types₀ []) (quote twice) twiceᴸ

Γ₁ : Env
Γ₁ = env types₀
  ( (quote _+_ , quote _+ᴸ_) ∷ (quote coin , quote coinᴸ) ∷ (quote one , quote oneᴸ)
  ∷ (quote upTo , quote upToᴸ) ∷ (quote twice , quote twiceᴸ) ∷ [])

unquoteDecl doubleᴸ = liftFun Γ₁ (quote double) doubleᴸ

Γ₂ : Env
Γ₂ = env types₀ ((quote double , quote doubleᴸ) ∷ Env.functions Γ₁)

unquoteDecl sharedCoinᴸ     = liftFun Γ₂ (quote sharedCoin) sharedCoinᴸ
unquoteDecl sharedByCallᴸ   = liftFun Γ₂ (quote sharedByCall) sharedByCallᴸ
unquoteDecl ignoredCoinᴸ    = liftFun Γ₂ (quote ignoredCoin) ignoredCoinᴸ
unquoteDecl ignoredFailureᴸ = liftFun Γ₂ (quote ignoredFailure) ignoredFailureᴸ
unquoteDecl sharedPairᴸ     = liftFun Γ₂ (quote sharedPair) sharedPairᴸ
unquoteDecl doubleRecᴸ      = liftFun Γ₂ (quote doubleRec) doubleRecᴸ
unquoteDecl contractedᴸ     = liftFun Γ₂ (quote contracted) contractedᴸ
unquoteDecl upToThreeᴸ      = liftFun Γ₂ (quote upToThree) upToThreeᴸ
unquoteDecl differentBindersᴸ = liftFun Γ₂ (quote differentBinders) differentBindersᴸ
unquoteDecl failedSumᴸ      = liftFun Γ₂ (quote failedSum) failedSumᴸ

unquoteDecl freshCoinsᴸ     = liftFun Γ₂ (quote freshCoins) freshCoinsᴸ

unquoteDecl unusedFailureᴸ  = liftFun Γ₂ (quote unusedFailure) unusedFailureᴸ
unquoteDecl freshPairᴸ      = liftFun Γ₂ (quote freshPair) freshPairᴸ
unquoteDecl twoWayPairᴸ     = liftFun Γ₂ (quote twoWayPair) twoWayPairᴸ

------------------------------------------------------------------------
-- Handwritten observations: a number is demanded to its end, a pair in both
-- fields.

observeNat : Natᴸ → Tree Nat
observeNat zeroᴸ           = ret zero
observeNat (sucᴸ n)        = mapᵀ suc (observeNat n)
observeNat (choiceᴺ i l r) = choice i (observeNat l) (observeNat r)
observeNat failᴺ           = fail

observePair : Pairᴸ → Tree (Nat × Nat)
observePair (pairᴸ a b)     = observeNat a >>=ᵀ λ x → observeNat b >>=ᵀ λ y → ret (x , y)
observePair (choiceᴾ i l r) = choice i (observePair l) (observePair r)
observePair failᴾ           = fail
