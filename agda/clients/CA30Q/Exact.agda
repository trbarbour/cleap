{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q, what holds of all four ways: they give the outcome of the ordinary search, for
-- every offer, evidence, budget, fuel, decisions and path. So the whole page is the same.
-- And the conditions for one search are nested: a chain's evidence, CA29Q's path, a witness.
module CA30Q.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA19F.Certified using (Offer; tree; Drawn-all; Chain-offer; chain-after-right)
open import CA19F.ClientRight using (outcome-right)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA20F.Judge using (Verdict; it-is; unknown; Right)
open import CA27B.Numbers using (go-on)
open import CA28O.Preset using (route-after)
open import CA28O.Way using (Along-route; all-on)
import CA29Q.ProposalRight as AskingRight
open import CA29S.Meet using (Witness-route)
open import CA29S.Right using (ask-tried-right; ask-tried-knows; along-route-witness; from-chain)
open import CA30C.Path using (witness-same)
import CA30C.Use as Indexed
open import CA30Q.Desk

------------------------------------------------------------------------
-- 1. Exact settlement

settle-right : (q : List (Nat × Nat) × Verdict) (o : Outcome (Nat × Nat)) → fst q ≡ answers o → Right (snd q) o → settle q o ≡ o
settle-right (xs , it-is s)   o l r = by l r
  where
  by : {xs : List (Nat × Nat)} {s : Status} → xs ≡ answers o → s ≡ status o → outcome xs s ≡ o
  by refl refl = refl
settle-right (xs , unknown _) o l r = refl

module _ (Q : Posed) (k m : Nat) where
  open Posed Q

  installed-exact : (δ : Decisions) → installed Q k m δ ≡ search m δ its-tree
  installed-exact []      = outcome-right k m offer [] args
  installed-exact (_ ∷ _) = refl

  evidence-exact : (e : Maybe (Drawn-all scope args × Chain-offer offer [] args)) (δ : Decisions) → by-evidence Q k m e δ ≡ search m δ its-tree
  evidence-exact (just (d , c)) δ = chain-after-right offer [] args d c k m δ
  evidence-exact nothing        δ = installed-exact δ

  path-list : (δ ρ : Decisions) → fst (Indexed.ask-path k m offer [] args δ ρ) ≡ answers (search m δ its-tree)
  path-list δ ρ = trans (cong fst (Indexed.same-ask-path k m offer [] args δ ρ)) (fst (ask-tried-right offer [] args k m δ (go-on ρ)))

  path-right : (δ ρ : Decisions) → Right (snd (Indexed.ask-path k m offer [] args δ ρ)) (search m δ its-tree)
  path-right δ ρ = subst (λ q → Right (snd q) (search m δ its-tree)) (sym (Indexed.same-ask-path k m offer [] args δ ρ)) (snd (ask-tried-right offer [] args k m δ (go-on ρ)))

  answer-exact : (p : Policy) (δ ρ : Decisions) → answer Q k m p δ ρ ≡ search m δ its-tree
  answer-exact certified δ ρ = evidence-exact evidence δ
  answer-exact asking    δ ρ = AskingRight.outcome-after k m offer [] args δ
  answer-exact indexed   δ ρ = settle-right (Indexed.ask-path k m offer [] args δ ρ) (search m δ its-tree) (path-list δ ρ) (path-right δ ρ)
  answer-exact ordinary  δ ρ = refl

  -- So a search that ends is told as ended, whatever became of the path.
  stays-exhausted : (p : Policy) (δ ρ : Decisions) → status (search m δ its-tree) ≡ exhausted → status (answer Q k m p δ ρ) ≡ exhausted
  stays-exhausted p δ ρ x = trans (cong status (answer-exact p δ ρ)) x

reply-exact : (p : Policy) (a : Ask) → reply p a ≡ reply ordinary a
reply-exact p (ask q k m δ ρ) = answer-exact (pose q) k m p δ ρ

page-exact : (p : Policy) (as : List Ask) → page p as ≡ page ordinary as
page-exact p []       = refl
page-exact p (a ∷ as) = both-same (reply-exact p a) (page-exact p as)
  where
  both-same : {o o′ : Outcome (Nat × Nat)} {os os′ : List (Outcome (Nat × Nat))} → o ≡ o′ → os ≡ os′ → o ∷ os ≡ o′ ∷ os′
  both-same refl refl = refl

total-exact : (p : Policy) (as : List Ask) → total (page p as) ≡ total (page ordinary as)
total-exact p as = cong total (page-exact p as)

------------------------------------------------------------------------
-- 2. The conditions are nested, for the question that is left after the decisions.

-- CA29Q's path is a witness, so CA30C's client knows the status wherever CA29Q's does by its path.
asking-is-indexed : (r : Route) → Along-route all-on r → Witness-route (go-on []) r
asking-is-indexed r h = witness-same (λ _ → refl) r (along-route-witness all-on r h)

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (γ : Envᴸ Δ) (k m : Nat) (δ : Decisions) where

  witness-knows : (ρ : Decisions) → Witness-route (go-on ρ) (route-after δ (route o [] γ)) → snd (Indexed.ask-path k m o [] γ δ ρ) ≡ it-is (status (search m δ (tree o [] γ)))
  witness-knows ρ w = trans (cong snd (Indexed.same-ask-path k m o [] γ δ ρ)) (ask-tried-knows o [] γ k m δ (go-on ρ) w)

  -- With no path named
  asking-knows : Along-route all-on (route-after δ (route o [] γ)) → snd (Indexed.ask-path k m o [] γ δ []) ≡ it-is (status (search m δ (tree o [] γ)))
  asking-knows h = witness-knows [] (asking-is-indexed (route-after δ (route o [] γ)) h)
