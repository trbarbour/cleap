{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A: the certified calls and the guide's `ask` give the same outcome. That is the
-- pairs in their order, each as often, and the status, for all numbers, budgets and FUELS.
module CA31A.Same where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (numᴸ)
open import Kics.Types using (Natᴸ; Pairᴸ; observePair)
open import CA19F.Certified
open import CA31A.Stock

-- The tree that the guide's `ask` searches
guide : (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → (t b c : Nat) → Tree (Nat × Nat)
guide f t b c = observePair (f (left []) (numᴸ t) (numᴸ b) (numᴸ c))

-- It's the tree of the offer, without a proof about either.
one-tree : (t b c : Nat) → tree joined-offer start (numbers t b c) ≡ guide joinedᴸ t b c
one-tree t b c = refl

module _ (k t b c fuel : Nat) where

  fit-same : ask-fit k t b c fuel ≡ ask fitᴸ t b c fuel
  fit-same = chain-right fit-offer start (numbers t b c) (drawn t b c) (fit-chain t b c) k fuel

  joined-same : ask-joined k t b c fuel ≡ ask joinedᴸ t b c fuel
  joined-same = chain-right joined-offer start (numbers t b c) (drawn t b c) (joined-chain t b c) k fuel

  heavy-same : ask-heavy k t b c fuel ≡ ask heavyᴸ t b c fuel
  heavy-same = chain-right heavy-offer start (numbers t b c) (drawn t b c) (heavy-chain t b c) k fuel

  -- After decisions, against the guide's search with the same decisions
  fit-after-same : (δ : Decisions) → fit-after k t b c fuel δ ≡ search fuel δ (guide fitᴸ t b c)
  fit-after-same = chain-after-right fit-offer start (numbers t b c) (drawn t b c) (fit-chain t b c) k fuel

  heavy-after-same : (δ : Decisions) → heavy-after k t b c fuel δ ≡ search fuel δ (guide heavyᴸ t b c)
  heavy-after-same = chain-after-right heavy-offer start (numbers t b c) (drawn t b c) (heavy-chain t b c) k fuel

  joined-after-same : (δ : Decisions) → joined-after k t b c fuel δ ≡ search fuel δ (guide joinedᴸ t b c)
  joined-after-same = chain-after-right joined-offer start (numbers t b c) (drawn t b c) (joined-chain t b c) k fuel
