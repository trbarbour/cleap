{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22O, what the user of a CA19F package runs: CA20F's kinds of evidence and its
-- shorter list of keys, one report, and two indexes that can be chosen separately. One
-- gathers the keys (CA21L), and the other finds a key's unknown for the solver (CA19G).
module CA22O.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (nothing-known)
open import CA18B.Hints using (size; items)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19G.Tools using (Tools; tools; module Hints)
open import CA20F.Support
open import CA20F.Judge using (Verdict; it-is; Priced; why; says; all-end; settle)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA21L.Distinct using (distinct-indexed; keys-indexed)
open import CA22O.Search

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- Which index is used
record Indexes : Set where
  constructor indexes
  field
    gathering solver : Bool
open Indexes public

-- The solver's keys: those that the guard's sum reads
sum-keys : (gathering : Bool) → Point → List ID
sum-keys false P = support P
sum-keys true  P = distinct-indexed (read (Point.numbers P) (items (Point.sum P)))

draw-keys : (gathering : Bool) → Point → List ID
draw-keys false P = keys-of P
draw-keys true  P = keys-indexed P

-- The keys counted for the status. Those of the sum are the solver's, and aren't gathered again.
counted : (gathering : Bool) → Evidence → Point → List ID → Priced
counted g none      P ks = nothing
counted g all-draws P ks = just (draw-keys g P)
counted g the-sum's P ks = just ks

told : {n : Nat} → Priced → Made n (Nat × Nat) → List (Nat × Nat) × Verdict
told {n} js (made xs w us) = xs , says {n} {Nat × Nat} w (all-end js us) (why js)

settled : {n : Nat} → Priced → Made n (Nat × Nat) → Outcome (Nat × Nat)
settled js (made xs w us) = outcome xs (both w (settle js us))

from-outcome : Outcome (Nat × Nat) → List (Nat × Nat) × Verdict
from-outcome (outcome xs s) = xs , it-is s

module _ (k m : Nat) where

  made-with : (T : (P : Point) (ks : List ID) → Tools (Point.scope P) ks) (ks : List ID) → Nat → Point → Made (size ks) (Nat × Nat)
  made-with T ks t P = Walk.walk (T P ks) k m [] (nothing-known (size ks))
    (Hints.itemsᵀ (T P ks) (Point.numbers P) (observePair (Point.after P)) (just t) (items (Point.sum P)))

  tools-for : (solver : Bool) (P : Point) (ks : List ID) → Tools (Point.scope P) ks
  tools-for b P ks = tools b false (Point.numbers P) ks

  -- `ks` is an argument, so that it is computed once.
  made-on : (solver : Bool) (ks : List ID) → Nat → Point → Made (size ks) (Nat × Nat)
  made-on b ks t P = made-with (tools-for b) ks t P

  quick-with : Indexes → Evidence → Nat → Point → List ID → List (Nat × Nat) × Verdict
  quick-with x v t P ks = once (told (counted (gathering x) v P ks)) (made-on (solver x) ks t P)

  whole-with : Indexes → Evidence → Nat → Point → List ID → Outcome (Nat × Nat)
  whole-with x v t P ks = once (settled (counted (gathering x) v P ks)) (made-on (solver x) ks t P)

  quick-by : Indexes → Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-by x v (hints-for t P) T = once (quick-with x v t P) (sum-keys (gathering x) P)
  quick-by x v plain           T = once from-outcome (search m [] T)

  whole-by : Indexes → Evidence → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-by x v (hints-for t P) T = once (whole-with x v t P) (sum-keys (gathering x) P)
  whole-by x v plain           T = search m [] T

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-by : List (Nat × Nat) × Verdict
    ask-quick-by = quick-by x v (route o s γ) (tree o s γ)

    ask-by : Outcome (Nat × Nat)
    ask-by = whole-by x v (route o s γ) (tree o s γ)
