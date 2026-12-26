{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L, what the user of a CA19F package runs: CA20F's report and its kinds of
-- evidence, with the test made once. Where all draws are counted and have fuel, the
-- status is known before any search, and `verdict-early` makes no report.
module CA22L.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Support
open import CA20F.Judge using (Verdict; it-is; Priced; why)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-on)
open import CA22L.Judge

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

module _ (m : Nat) where

  from-one : {n : Nat} → Priced → Report n (Nat × Nat) → List (Nat × Nat) × Verdict
  from-one js (report xs w us _ _) = xs , says-once w (has-fuel js m) us (why js)

  from-outcome : Outcome (Nat × Nat) → List (Nat × Nat) × Verdict
  from-outcome (outcome xs s) = xs , it-is s

module _ (k m : Nat) where

  quick-once : Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-once v (hints-for t P) T = once (from-one m (priced v P)) (report-on k m t P)
  quick-once v plain           T = once (from-outcome m) (search m [] T)

  whole-once : Evidence → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-once v (hints-for t P) T = once (finish-once (priced v P) m) (report-on k m t P)
  whole-once v plain           T = search m [] T

  -- The status alone. A report is made only if all draws together cost more than the fuel.
  if-covered : Bool → Verdict → Verdict
  if-covered true  _ = it-is exhausted
  if-covered false w = w

  early : Evidence → Route → Verdict → Verdict
  early all-draws (hints-for t P) w = if-covered (has-fuel (priced all-draws P) m) w
  early _         _               w = w

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-once : List (Nat × Nat) × Verdict
    ask-quick-once = quick-once v (route o s γ) (tree o s γ)

    ask-once : Outcome (Nat × Nat)
    ask-once = whole-once v (route o s γ) (tree o s γ)

    verdict-early : Verdict
    verdict-early = early v (route o s γ) (snd ask-quick-once)
