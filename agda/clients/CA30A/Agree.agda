{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A, CA19F.Certified beside the installed clients. For a chain it gives the outcome
-- of CA19F.Client and of CA19F.Improved: the same answers in the same order, each as often,
-- and the same status. These two take no decisions, so after some the ordinary search is the
-- reference (`chain-after-right`), and no decisions are the fresh call.
module CA30A.Agree where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime using (Supply)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
import CA19F.Client as Client
import CA19F.ClientRight as Client-right
import CA19F.Improved as Improved
import CA19F.ImprovedRight as Improved-right
open import CA19F.Certified

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (d : Drawn-all Δ γ) (c : Chain-offer o s γ) where

  as-client : (k m : Nat) → ask-chain o s γ d c k m ≡ Client.ask k m o s γ
  as-client k m = trans (chain-right o s γ d c k m) (sym (Client-right.outcome-right k m o s γ))

  as-improved : (k m : Nat) → ask-chain o s γ d c k m ≡ Improved.ask k m o s γ
  as-improved k m = trans (chain-right o s γ d c k m) (sym (Improved-right.outcome-right k m o s γ))

  no-decisions : (k m : Nat) → ask-chain-after o s γ d c k m [] ≡ ask-chain o s γ d c k m
  no-decisions k m = trans (chain-after-right o s γ d c k m []) (sym (chain-right o s γ d c k m))

  -- The budget changes the work and not the outcome, and the evidence changes neither.
  any-budget : (k l m : Nat) (d′ : Drawn-all Δ γ) (c′ : Chain-offer o s γ) → ask-chain o s γ d c k m ≡ ask-chain o s γ d′ c′ l m
  any-budget k l m d′ c′ = trans (chain-right o s γ d c k m) (sym (chain-right o s γ d′ c′ l m))
