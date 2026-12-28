{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B, what runs: CA30C's client that tries a path, and settles by itself. It makes
-- one report. If that doesn't say how the ordinary search ends, the path is tried. If the
-- path is refused too, the ordinary search goes through the subtrees that the report has as
-- skipped, and through nothing else.
module CA31B.Settle where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA15E.Prune using (Skip)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA22L.Judge using (has-fuel; settle-each)
open import CA22O.Search using (Made; made)
open import CA22O.Use using (sum-keys; made-on)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Way using (Decided)
open import CA30C.Once using (met?)
open import CA30C.Path using (bits; follow)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

module _ {n : Nat} {A : Set} {P : Set} where

  -- Something was skipped, and the fuel isn't enough for all keys.
  by-path : Decided P → List (Skip n A) → Status
  by-path (inl _) us = cut
  by-path (inr _) us = settle-each us

  by-fuel : Bool → Decided P → List (Skip n A) → Status
  by-fuel true  d us = exhausted
  by-fuel false d us = by-path d us

  -- Each question is asked only if the ones before it are open: did the search itself come to
  -- the end of its fuel, was anything skipped, is there fuel for all keys, is the path good?
  status-from : Status → List (Skip n A) → Bool → Decided P → Status
  status-from cut       us         b d = cut
  status-from exhausted []         b d = exhausted
  status-from exhausted us@(_ ∷ _) b d = by-fuel b d us

  settled-by : Bool → Decided P → Made n A → Outcome A
  settled-by b d (made xs w us) = outcome xs (status-from w us b d)

module _ (k m : Nat) where

  -- One list of keys, for the solver, for the status and for the path
  whole-on : Assignment → Nat → Point → List ID → Outcome (Nat × Nat)
  whole-on e t P ks = once (settled-by (has-fuel (just ks) m) (met? e [] P ks)) (made-on k m true ks t P)

  whole : Assignment → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole e (hints-for t P) T = once (whole-on e t P) (sum-keys true P)
  whole e plain           T = search m [] T

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    -- After the decisions `δ`, with a path or with the path of some decisions
    settle-tried : Assignment → Outcome (Nat × Nat)
    settle-tried p = whole p (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

    settle-path : Decisions → Outcome (Nat × Nat)
    settle-path ρ = settle-tried (follow (bits ρ))
