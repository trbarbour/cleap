{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29Q, a proposal for a client of a CA19F package. Nothing is installed: a user of
-- CA19F.Client would change to it by the import.
--
--   ask-quick k m o s γ          the names and types of CA19F.Client and CA19F.Improved
--   ask k m o s γ
--   ask-quick-after k m δ o s γ  the same after the decisions δ
--   ask-after k m δ o s γ
--
-- The search is that of CA19F.Improved. Where its evidence doesn't know the status, the path
-- that always goes on is tried (CA28O). If it asks for every key of the sum, the status is
-- "cut", and there is no second search. If not, `ask-quick` says that it isn't known, and
-- `ask` settles it as CA19F does. The user hands over no certificate. That a chain is never
-- refused is a theorem about it (`ProposalRight.chain-known`).
module CA29Q.Proposal where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told)
open import CA19F.Package public hiding (quick; whole; ask-quick; ask)
open import CA19F.Program using (Point)
open import CA20F.Judge using (Verdict; it-is; unknown)
open import CA20F.Use using (the-sum's)
open import CA22O.Search using (Made)
open import CA22O.Use using (sum-keys; counted; made-on)
open import CA23Q.Use using (told-late; settled-late)
open import CA24P.Package using (without-reason; both-indexes)
open import CA25A.Use using (led-by)
open import CA26O.Use using (leader)
open import CA27O.Use using (by-index; quick-from)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Way

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

------------------------------------------------------------------------
-- 1. Which of the four ways a query goes

data Way : Set where
  without-hints : Way      -- no package, or a target that isn't known: the ordinary search
  path-good     : Way      -- one search for each reply
  path-refused  : Way      -- the status may stay unknown, and is settled as in CA19F

way-by : {P : Set} → Decided P → Way
way-by (inl _) = path-good
way-by (inr _) = path-refused

way-of : Route → Way
way-of plain               = without-hints
way-of r@(hints-for _ _) = way-by (along-route? all-on r)

------------------------------------------------------------------------
-- 2. The replies for a route

if-good : {P : Set} → Decided P → Verdict → Verdict
if-good (inl _) w = it-is cut
if-good (inr _) w = w

-- The path is looked at only when the status isn't known.
refined : Route → List (Nat × Nat) × Verdict → List (Nat × Nat) × Verdict
refined r (xs , it-is s)     = xs , it-is s
refined r (xs , w@(unknown _)) = xs , if-good (along-route? all-on r) w

-- `settled` is looked at only when the path is refused too.
settled-by : List (Nat × Nat) × Verdict → Outcome (Nat × Nat) → Outcome (Nat × Nat)
settled-by (xs , it-is s)   settled = outcome xs s
settled-by (xs , unknown _) settled = settled

module _ (k m : Nat) where

  explained : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  explained r T = once (refined r) (quick-from k m by-index both-indexes the-sum's r T)

  quick : Route → Tree (Nat × Nat) → List (Nat × Nat) × Told
  quick r T = once without-reason (explained r T)

  private
    -- One report for the verdict and for settling
    from-report : Nat → (P : Point) → List ID → {n : Nat} → Made n (Nat × Nat) → Outcome (Nat × Nat)
    from-report t P ks M = settled-by (refined (hints-for t P) (told-late m (counted true the-sum's P ks) M)) (settled-late m (counted true the-sum's P ks) M)

    whole-with : Nat → Point → List ID → Outcome (Nat × Nat)
    whole-with t P ks = once (from-report t P ks) (made-on k m true (led-by (leader true P) ks) t P)

  whole : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole (hints-for t P) T = once (whole-with t P) (sum-keys true P)
  whole plain           T = search m [] T

------------------------------------------------------------------------
-- 3. For an offer, before and after some decisions

-- With nothing decided nothing is copied.
taken : Decisions → Route → Route
taken []        r = r
taken δ@(_ ∷ _) r = route-after δ r

taken-tree : Decisions → Tree (Nat × Nat) → Tree (Nat × Nat)
taken-tree []        T = T
taken-tree δ@(_ ∷ _) T = tree-after δ T

module _ (k m : Nat) where

  module _ (δ : Decisions) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-after : List (Nat × Nat) × Told
    ask-quick-after = quick k m (taken δ (route o s γ)) (taken-tree δ (tree o s γ))

    ask-after : Outcome (Nat × Nat)
    ask-after = whole k m (taken δ (route o s γ)) (taken-tree δ (tree o s γ))

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick : List (Nat × Nat) × Told
    ask-quick = quick k m (route o s γ) (tree o s γ)

    ask : Outcome (Nat × Nat)
    ask = whole k m (route o s γ) (tree o s γ)
