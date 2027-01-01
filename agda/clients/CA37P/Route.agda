{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37P, a private route: the amount due may have a choice, if the decisions settle it. The caller gives the number that it is AFTER the
-- decisions, with a proof. Then the solver runs, with the keys of the draws after the decisions. CA36P's caller needs the
-- number before them, and sends each amount with a choice to the ordinary search.
module CA37P.Route where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ ; valueᴸ)
open import Meaning.Demand using (Ctx ; nat ; _⊗_ ; Exp)
open import Search.Programs using (numᴸ)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; checked ; ordinary ; Package ; route ; tree)
open import CA19F.Program using (at-test)
open import CA28O.Preset using (resolve ; resolve-point ; route-after ; tree-after)
open import CA35P.Skip using (at-end ; whole-but)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} where

  Settled-target : Offer e f → Envᴸ Δ → Decisions → Set
  Settled-target (checked p)  γ δ = Σ Nat λ n → resolve δ (valueᴸ (Package.owed p) γ) ≡ numᴸ n
  Settled-target (ordinary _) γ δ = ⊤

  -- For these decisions only
  data Settled-amount (o : Offer e f) (γ : Envᴸ Δ) (δ : Decisions) : Set where
    number-after : Settled-target o γ δ → Settled-amount o γ δ
    computed     : Settled-amount o γ δ

  ask-settled : (k m : Nat) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) → Settled-amount o γ δ → Outcome (Nat × Nat)
  ask-settled k m (checked p)    s γ δ (number-after (n , _)) = whole-but k m n (resolve-point δ (at-test (Package.program p) s γ)) (at-end (Package.program p) (Package.owed p) s γ)
  ask-settled k m o@(ordinary _) s γ δ (number-after _)       = Installed.whole k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
  ask-settled k m o              s γ δ computed               = Installed.whole k m (route-after δ (route o s γ)) (tree-after δ (tree o s γ))
