{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F, what the user of a CA19F package runs. The solver gets the keys of the sum.
-- For the status the user names the evidence. The packages and the ordinary search are
-- those of CA19F.
module CA20F.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune hiding (finish)
open import CA15E.Sound using (begin)
open import CA18B.Hints using (size; key; hinted)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Support
open import CA20F.Judge

data Evidence : Set where
  none      : Evidence   -- the status is unknown where a subtree was skipped
  all-draws : Evidence   -- fuel for the open keys of every number that was drawn
  the-sum's : Evidence   -- fuel for the open keys of the sum alone

priced : Evidence → Point → Priced
priced none      P = nothing
priced all-draws P = just (keys-of P)
priced the-sum's P = just (support P)

module _ (k m : Nat) where

  -- `ks` is an argument, so that it is computed once. The result is for any list.
  report-with : (ks : List ID) → Nat → Point → Report (size ks) (Nat × Nat)
  report-with ks t P = begin (size ks) (key ks) k m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks)

  report-on : (t : Nat) (P : Point) → Report (size (support P)) (Nat × Nat)
  report-on t P = report-with (support P) t P

  -- One report for both
  from-one : {n : Nat} → Priced → Report n (Nat × Nat) → List (Nat × Nat) × Verdict
  from-one js R = found R , judge js R

  quick : Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick v (hints-for t P) T = from-one (priced v P) (report-on t P)
  quick v plain           T = answers (search m [] T) , it-is (status (search m [] T))

  whole : Evidence → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole v (hints-for t P) T = finish (priced v P) (report-on t P)
  whole v plain           T = search m [] T

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick : List (Nat × Nat) × Verdict
    ask-quick = quick v (route o s γ) (tree o s γ)

    ask : Outcome (Nat × Nat)
    ask = whole v (route o s γ) (tree o s γ)
