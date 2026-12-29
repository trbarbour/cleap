{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P, the theorems: the outcome is the ordinary search's for EVERY rule, solver
-- budget, fuel, guide and earlier decisions. So a rule can only make the client faster or
-- slower. What it can cost is limited by the credit that it gives.
module CA33P.Right where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (visits; skipped)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Support using (support)
open import CA20F.Use using (the-sum's; report-on)
open import CA22O.Search using (Made)
open import CA22O.Use using (sum-keys; made-on)
open import CA23Q.Use using (whole-one)
open import CA24P.Package using (both-indexes)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (Fits; fits-after)
open import CA31B.Visits using (settling; all-nodes)
open import CA32Q.Bound using (walked; at-most-credit)
open import CA31Q.Join using (joined)
open import CA32C.Cost using (over)
open import CA32Q.Credit using (cost)
open import CA32Q.Join using (start; capped)
open import CA32Q.Right using (capped-right; no-probe; with-enough; with-less)
open import CA33P.Rule

module _ (rule : CreditRule) (k m : Nat) (g : Assignment) where

  -- The credit that the rule gives to a query
  given : (t : Nat) (P : Point) → Nat
  given t P = rule (sum-keys true P) (made-on k m true (sum-keys true P) t P)

  -- It is CA32Q's client with that credit, and with as many probes.
  as-capped : (t : Nat) (P : Point) (T : Tree (Nat × Nat)) → ruled rule k m g (hints-for t P) T ≡ capped k m (given t P) (given t P) g (hints-for t P) T
  as-capped t P T = refl

  ruled-right : (w : Route) (T : Tree (Nat × Nat)) → Fits w T → ruled rule k m g w T ≡ search m [] T
  ruled-right plain           T h = refl
  ruled-right (hints-for t P) T h = capped-right k m (given t P) (given t P) g (hints-for t P) T h

  -- WHEN THE HUNT IS WON OR LOST. If the credit covers what the hunt costs, this is the client
  -- without that limit (CA31Q). If it doesn't, it is the one that settles at once (CA23Q).
  module _ (t : Nat) (P : Point) (T : Tree (Nat × Nat)) where

    private
      line = start t P (sum-keys true P)
      price = over g (cost g) (given t P) line

    if-covered : (d : Nat) → given t P ≡ price + d → ruled rule k m g (hints-for t P) T ≡ joined k m (given t P) 0 g (hints-for t P) T
    if-covered d e = trans (cong (λ c → capped k m (given t P) c g (hints-for t P) T) e) (with-enough k m (given t P) g t P T d)

    if-not : suc (given t P) ≤ price → ruled rule k m g (hints-for t P) T ≡ whole-one k m both-indexes the-sum's (hints-for t P) T
    if-not h = with-less k m (given t P) g t P T (given t P) h

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    -- Answers, order, repetitions and status
    ask-ruled-right : ask-ruled rule k m g o s γ δ ≡ search m δ (tree o s γ)
    ask-ruled-right = trans (ruled-right (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))

-- The same reply for any two rules, solver budgets and guides
same-reply : (rule rule′ : CreditRule) (k k′ m : Nat) (g g′ : Assignment) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions)
           → ask-ruled rule k m g o s γ δ ≡ ask-ruled rule′ k′ m g′ o s γ δ
same-reply rule rule′ k k′ m g g′ o s γ δ = trans (ask-ruled-right rule k m g o s γ δ) (sym (ask-ruled-right rule′ k′ m g′ o s γ δ))

-- No round is the landed client that settles its report at once (CA23Q).
no-round : (k m : Nat) (g : Assignment) (w : Route) (T : Tree (Nat × Nat)) → ruled (rounds 0) k m g w T ≡ whole-one k m both-indexes the-sum's w T
no-round k m g plain           T = refl
no-round k m g (hints-for t P) T = no-probe k m 0 g (hints-for t P) T

-- WHAT IT COSTS AT MOST: the nodes of the ordinary search, and the given rounds. This needs
-- no premise about the query.
at-most-rounds : (a k m : Nat) (g : Assignment) (t : Nat) (P : Point) → let R = report-on k m t P ; c = a * one-round (support P) in
  (visits R + settling (skipped R)) + walked k m c c g t P ≤ all-nodes k m t P + a * one-round (support P)
at-most-rounds a k m g t P = at-most-credit k m c c g t P
  where
  c = a * one-round (support P)
