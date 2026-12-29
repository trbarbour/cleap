{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P, what runs: CA32Q's client, and a rule gives the credit for the hunt. The rule
-- may look at all that the client has before the hunt begins: the list of keys, and the first
-- report. It is asked only if the report leaves the status open.
module CA33P.Rule where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA18B.Hints using (size)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA22L.Judge using (has-fuel)
open import CA22O.Search using (Made)
open import CA22O.Use using (sum-keys; made-on)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.Way using (Decided)
open import CA31B.Settle using (settled-by)
open import CA32C.Cost using (long)
open import CA32Q.Join using (start; Path; path?)
open import CA32Q.Metered using (hunt)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- The keys, and the report that the solver made with them
CreditRule : Set
CreditRule = (ks : List ID) → Made (size ks) (Nat × Nat) → Nat

module _ (rule : CreditRule) (k m : Nat) (g : Assignment) where

  -- There is no other limit on the number of probes.
  hunt-for : (t : Nat) (P : Point) (ks : List ID) (c : Nat) → Decided (Path (fst (hunt g c (start t P ks) c)))
  hunt-for t P ks c = path? (fst (hunt g c (start t P ks) c))

  from-report : (t : Nat) (P : Point) (ks : List ID) → Made (size ks) (Nat × Nat) → Outcome (Nat × Nat)
  from-report t P ks M = settled-by (has-fuel (just ks) m) (hunt-for t P ks (rule ks M)) M

  ruled-on : (t : Nat) (P : Point) → List ID → Outcome (Nat × Nat)
  ruled-on t P ks = once (from-report t P ks) (made-on k m true ks t P)

  ruled : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  ruled (hints-for t P) T = once (ruled-on t P) (sum-keys true P)
  ruled plain           T = search m [] T

  -- After the decisions `δ`, which are taken first
  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    ask-ruled : Outcome (Nat × Nat)
    ask-ruled = ruled (route-after δ (route o s γ)) (tree-after δ (tree o s γ))

------------------------------------------------------------------------
-- THE RULE. One probe that meets every key once, each new for the index, pays one for the
-- choice, at most the key's length to look it up, and twice the length to decide it. That is
-- the price of one round. The credit is a fixed number of rounds.

one-round : List ID → Nat
one-round []       = 0
one-round (i ∷ is) = suc (long i + (long i + long i)) + one-round is

rounds : Nat → CreditRule
rounds a ks _ = a * one-round ks

-- Four of them. The number was chosen on the first part of the test set, and committed
-- before anything of the second part was run (ca33p/plan.txt and ca33p/tuning.txt).
four-rounds : CreditRule
four-rounds = rounds 4
