{-# OPTIONS --safe --cubical-compatible #-}

-- What holds of CA19F.Improved, for every offer, solver budget and fuel. `answers-right`,
-- `told-right` and `outcome-right` have the names and types that they have in
-- CA19F.ClientRight, so a user's proof goes over with the import. The others compare it with
-- CA19F.Client. The proofs are step CA27O's.
module CA19F.ImprovedRight where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using () renaming (it-is to told-is)
import CA19F.Client as Client
import CA19F.ClientRight as Installed
open import CA19F.Improved
open import CA19F.Right public using (Right)
import CA20F.Judge as Judge
open import CA20F.Use using (the-sum's)
open import CA24P.Package using (forget; both-indexes)
open import CA27O.Use using (by-index)
import CA27O.Right as Study

module _ (k m : Nat) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  private
    reference = search m [] (tree o s γ)
    refined = Study.improved-mode k m by-index both-indexes o s γ
    verdict = snd (Study.reply k m by-index both-indexes o s γ the-sum's)

  -- Beside CA19F.Client: the same answers, no status lost, and the same outcome.
  same-answers : fst (ask-quick k m o s γ) ≡ fst (Client.ask-quick k m o s γ)
  same-answers = Study.same-answers refined

  nothing-lost : (w : Status) → snd (Client.ask-quick k m o s γ) ≡ told-is w → snd (ask-quick k m o s γ) ≡ told-is w
  nothing-lost w h = cong forget (Study.keeps refined w h)

  same-outcome : ask k m o s γ ≡ Client.ask k m o s γ
  same-outcome = Study.settled-same k m by-index both-indexes o s γ the-sum's

  -- Beside the ordinary search: the theorems for a user
  answers-right : fst (ask-quick k m o s γ) ≡ answers reference
  answers-right = trans same-answers (Installed.answers-right k m o s γ)

  told-right : Right (snd (ask-quick k m o s γ)) reference
  told-right = by verdict (Study.reply-right k m by-index both-indexes o s γ the-sum's)
    where
    by : (w : Judge.Verdict) → Judge.Right w reference → Right (forget w) reference
    by (Judge.it-is _)   h = h
    by (Judge.unknown _) h = tt

  outcome-right : ask k m o s γ ≡ reference
  outcome-right = trans same-outcome (Installed.outcome-right k m o s γ)
