{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, the theorems about chains: one search gives the ordinary search's outcome, for
-- every budget and fuel, and after all decisions. Nothing is asked of a user but the chain.
module CA28O.ChainsRight where

open import Kics.Base
open import Kics.Runtime using (Decisions; Supply; search)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA19F.Package using (Offer; tree)
open import CA19F.Queries using (change-offer; wider-offer)
open import CA27B.Chains using (Drawn-all; Chain-offer; offer-through)
open import CA28O.Chains
open import CA28O.Right

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (d : Drawn-all Δ γ) (c : Chain-offer o s γ) where

  chain-right : (k m : Nat) → ask-chain o s γ d c k m ≡ search m [] (tree o s γ)
  chain-right k m = ask-right o s γ k m (offer-through o s γ d c)

  chain-after-right : (k m : Nat) (δ : Decisions) → ask-chain-after o s γ d c k m δ ≡ search m δ (tree o s γ)
  chain-after-right k m δ = after-right o s γ k m δ (chain-after o s γ d c δ)

-- Two generated queries, for all arguments
module _ (k m : Nat) (δ : Decisions) where

  change-right : (t b c : Nat) → ask-change k m δ t b c ≡ search m δ (tree change-offer [] (change-args t b c))
  change-right t b c = chain-after-right change-offer [] (change-args t b c) (change-drawn t b c) (change-chain t b c) k m δ

  wider-right : (t u b c : Nat) → ask-wider k m δ t u b c ≡ search m δ (tree wider-offer [] (wider-args t u b c))
  wider-right t u b c = chain-after-right wider-offer [] (wider-args t u b c) (wider-drawn t u b c) (wider-chain t u b c) k m δ
