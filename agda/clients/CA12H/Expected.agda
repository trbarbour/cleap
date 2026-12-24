{-# OPTIONS --safe --cubical-compatible #-}

-- What three declarations of Kics.Examples should mean, WRITTEN BY HAND from their
-- text. This module imports the source language alone: no reifier, no generator, no
-- registry and no example. agda/ca12h/replay.sh checks that, and also that the
-- three lines still read as quoted here.
--
--     sharedCoin = bind x ⇐ coin inn (x + x)
--     freshCoins = coin + fresh coin
--     twoWayPair = bind x ⇐ (0 ⁇ 0) inn pair x x
module CA12H.Expected where

open import Kics.Base
open import Meaning.Demand using (∅; _▸_; nat; _⊗_; Exp; here; there;
  var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; bindᵉ; call; rec; ε; _▹_)

------------------------------------------------------------------------
-- Source terms. `here` is the newest binder, and `there` the one before it.

-- coin = 0 ⁇ 1
coin : Exp ∅ nat
coin = zeroᵉ ⁇ᵉ sucᵉ zeroᵉ

-- zero + m = m ; suc n + m = suc (n + m). In the step the newest variable is `n + m`.
plus : Exp (∅ ▸ nat ▸ nat) nat
plus = rec (var (there here)) (var here) (sucᵉ (var here))

-- One draw, and both uses read its binder.
sharedCoin : Exp ∅ nat
sharedCoin = bindᵉ (call coin ε) (call plus (ε ▹ var here ▹ var here))

-- No binder. Each argument is a draw of its own.
freshCoins : Exp ∅ nat
freshCoins = call plus (ε ▹ call coin ε ▹ call coin ε)

-- One draw between equal values, and both fields read its binder.
twoWayPair : Exp ∅ (nat ⊗ nat)
twoWayPair = bindᵉ (zeroᵉ ⁇ᵉ zeroᵉ) (pairᵉ (var here) (var here))

------------------------------------------------------------------------
-- Origins. A tree of what is looked at, first to last, in which every look at a
-- choice names its draw: 0 for the draw that is met first, then 1. A draw that is
-- read again stands there again, under the number that it has.

data Sited (A : Set) : Set where
  leaf : A → Sited A
  draw : Nat → Sited A → Sited A → Sited A
  none : Sited A

-- `x + x` looks at x, and then at the SAME x.
sharedCoin-origins : Sited Nat
sharedCoin-origins = draw 0 (draw 0 (leaf 0) (leaf 1)) (draw 0 (leaf 1) (leaf 2))

-- The same shape and the same leaves, but the second look is at another draw.
freshCoins-origins : Sited Nat
freshCoins-origins = draw 0 (draw 1 (leaf 0) (leaf 1)) (draw 1 (leaf 1) (leaf 2))

twoWayPair-origins : Sited (Nat × Nat)
twoWayPair-origins = draw 0 (draw 0 (leaf (0 , 0)) (leaf (0 , 0))) (draw 0 (leaf (0 , 0)) (leaf (0 , 0)))
