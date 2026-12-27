{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q, CA28O's typed chain beside both installed clients and the proposal. For a chain
-- all four give one outcome, the ordinary search's. After some decisions the installed
-- clients have no such function, and the reference is the ordinary search.
module CA29Q.Compare where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
import CA19F.Client as Client
import CA19F.ClientRight as ClientRight
import CA19F.Improved as Improved
import CA19F.ImprovedRight as ImprovedRight
open import CA27B.Chains using (Drawn-all; Chain-offer)
open import CA28O.Chains using (ask-chain; ask-chain-after)
open import CA28O.ChainsRight using (chain-right; chain-after-right)
open import CA28O.Way
open import CA29Q.Proposal
open import CA29Q.ProposalRight

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (d : Drawn-all Δ γ) (c : Chain-offer o s γ) where

  as-client : ask-chain o s γ d c k m ≡ Client.ask k m o s γ
  as-client = trans (chain-right o s γ d c k m) (sym (ClientRight.outcome-right k m o s γ))

  as-improved : ask-chain o s γ d c k m ≡ Improved.ask k m o s γ
  as-improved = trans (chain-right o s γ d c k m) (sym (ImprovedRight.outcome-right k m o s γ))

  as-proposal : ask-chain o s γ d c k m ≡ ask k m o s γ
  as-proposal = trans (chain-right o s γ d c k m) (sym (outcome-right k m o s γ))

  as-proposal-after : (δ : Decisions) → ask-chain-after o s γ d c k m δ ≡ ask-after k m δ o s γ
  as-proposal-after δ = trans (chain-after-right o s γ d c k m δ) (sym (outcome-after k m o s γ δ))

  -- The path of a chain is never refused.
  chain-way : (δ : Decisions) → (way-of (taken δ (route o s γ)) ≡ path-refused) → ⊥
  chain-way δ = by (taken δ (route o s γ)) (chain-good k m o s γ δ d c)
    where
    by : (r : Route) → Along-route all-on r → (way-of r ≡ path-refused) → ⊥
    by plain           p ()
    by (hints-for t P) p = on (along-route? all-on (hints-for t P))
      where
      on : (q : Decided (Along-route all-on (hints-for t P))) → way-by q ≡ path-refused → ⊥
      on (inl _) ()
      on (inr n) _ = n p
