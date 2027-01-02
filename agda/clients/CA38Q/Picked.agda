{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38Q: CA38B's caller with something that picks the search from the bounds and the target. Whatever it picks, every request keeps its reply. And a
-- refusal is about the request and x's bound alone, so nothing that is picked can help there.
module CA38Q.Picked where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime using (Supply)
open import CA15E.Assignments using (Assignment)
open import CA35B.Language using (Request; meant)
open import CA35Q.Caller using (Reply; unsupported)
open import CA36B.Guard using (target-only)
open import CA37A.Select using (no-route)
open import CA37Q.Caller using (Strategy; solving)
import CA37Q.Caller as One-guard
open import CA37Q.Wide using (wide)
open import CA38A.Rule using (aimed)
open import CA38B.Caller
open import CA38B.Fast using (quick-two)

------------------------------------------------------------------------
-- 1. What runs

Pick : Set
Pick = (b t c : Nat) → Strategy

-- CA37Q's rule, CA38A's, and none: always the solver for the target
by-length by-target always : Pick
by-length b t c = One-guard.chosen c
by-target       = aimed
always    b t c = solving target-only

ask : Pick → (k : Nat) (p : Assignment) (s : Supply) (r : Request) (b t c fuel : Nat) → Reply
ask pick k p s r b t c fuel = ask-by k p s (pick b t c) r b t c fuel

------------------------------------------------------------------------
-- 2. What is proved

module _ (k : Nat) (p : Assignment) (s : Supply) where

  -- Two picks have one reply, at every fuel.
  any-pick : (one other : Pick) (r : Request) (b t c fuel : Nat) → ask one k p s r b t c fuel ≡ ask other k p s r b t c fuel
  any-pick one other r b t c fuel = no-difference k p s (one b t c) (other b t c) r b t c fuel

  -- What CA37Q supports keeps CA37Q's reply.
  earlier-kept : (pick : Pick) (r : Request) (b t c fuel : Nat) → (One-guard.ask k p s r b t c fuel ≡ unsupported → ⊥) → ask pick k p s r b t c fuel ≡ One-guard.ask k p s r b t c fuel
  earlier-kept pick r b t c fuel n = trans (any-pick pick by-length r b t c fuel) (as-before k p s (One-guard.chosen c) r b t c fuel n)

  -- The promises of CA38B
  picked-kept : (pick : Pick) (r : Request) (b t c fuel : Nat) → Promise k p s r b t c (ask pick k p s r b t c fuel)
  picked-kept pick r b t c fuel = kept k p s (pick b t c) r b t c fuel

  -- Where the selection finds nothing, every pick refuses, for all targets, bounds of z and fuels.
  always-refused : (pick : Pick) (r : Request) (b : Nat) → wide r b ≡ no-route → quick-two (meant r) b ≡ nothing → (t c fuel : Nat) → ask pick k p s r b t c fuel ≡ unsupported
  always-refused pick r b e f t c fuel = trans (cong (λ q → carry k p s (pick b t c) q r b t c fuel) e) (by (pick b t c) f)
    where
    by : (σ : Strategy) {m : Maybe _} → m ≡ nothing → with-two-guards k p s σ m b t c fuel ≡ unsupported
    by One-guard.ordinary    refl = refl
    by (One-guard.solving _) refl = refl
