{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23Q, what the user of a CA19F package runs: CA22O's search with its two indexes,
-- and one test for all skipped subtrees, which is CA22L's. The test is made only if a
-- subtree was skipped. With no evidence, or nothing skipped, no key is counted.
--
-- `verdict-alone` is for a user who wants no answers. With the evidence of all draws it
-- tests first, and with fuel for all of them it makes no report. If the test fails, its
-- result is used again.
module CA23Q.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Skip)
open import CA19F.Program using (Point)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel; Why; Priced; why)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA22L.Judge using (has-fuel; settle-each)
open import CA22O.Search
open import CA22O.Use

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

if-covered : Bool → Why → Verdict
if-covered true  w = it-is exhausted
if-covered false w = unknown w

module _ {n : Nat} {A : Set} where

  -- The test comes last: after the status of the part that was walked, and after the
  -- question whether anything was skipped.
  says-late : Status → List (Skip n A) → Bool → Why → Verdict
  says-late cut       us      b w = it-is cut
  says-late exhausted []      b w = it-is exhausted
  says-late exhausted (_ ∷ _) b w = if-covered b w

  settle-if : Bool → List (Skip n A) → Status
  settle-if true  us = exhausted
  settle-if false us = settle-each us

  settle-late : List (Skip n A) → Bool → Status
  settle-late []         b = exhausted
  settle-late us@(_ ∷ _) b = settle-if b us

module _ {n : Nat} (m : Nat) where

  told-late : Priced → Made n (Nat × Nat) → List (Nat × Nat) × Verdict
  told-late js (made xs w us) = xs , says-late w us (has-fuel js m) (why js)

  settled-late : Priced → Made n (Nat × Nat) → Outcome (Nat × Nat)
  settled-late js (made xs w us) = outcome xs (both w (settle-late us (has-fuel js m)))

  -- The test is made already.
  verdict-given : Bool → Made n (Nat × Nat) → Verdict
  verdict-given b (made _ w us) = says-late w us b too-little-fuel

module _ (k m : Nat) where

  quick-with-one : Indexes → Evidence → Nat → Point → List ID → List (Nat × Nat) × Verdict
  quick-with-one x v t P ks = once (told-late m (counted (gathering x) v P ks)) (made-on k m (solver x) ks t P)

  whole-with-one : Indexes → Evidence → Nat → Point → List ID → Outcome (Nat × Nat)
  whole-with-one x v t P ks = once (settled-late m (counted (gathering x) v P ks)) (made-on k m (solver x) ks t P)

  quick-one : Indexes → Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-one x v (hints-for t P) T = once (quick-with-one x v t P) (sum-keys (gathering x) P)
  quick-one x v plain           T = once from-outcome (search m [] T)

  whole-one : Indexes → Evidence → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-one x v (hints-for t P) T = once (whole-with-one x v t P) (sum-keys (gathering x) P)
  whole-one x v plain           T = search m [] T

  searched : Indexes → Nat → Point → Bool → List ID → Verdict
  searched x t P b ks = verdict-given m b (made-on k m (solver x) ks t P)

  test-first : Indexes → Nat → Point → Bool → Verdict
  test-first x t P true  = it-is exhausted
  test-first x t P false = once (searched x t P false) (sum-keys (gathering x) P)

  alone : Indexes → Evidence → Route → Tree (Nat × Nat) → Verdict
  alone x all-draws (hints-for t P) T = test-first x t P (has-fuel (just (draw-keys (gathering x) P)) m)
  alone x none      r               T = snd (quick-one x none r T)
  alone x the-sum's r               T = snd (quick-one x the-sum's r T)
  alone x all-draws plain           T = snd (quick-one x all-draws plain T)

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (x : Indexes) (v : Evidence) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-one : List (Nat × Nat) × Verdict
    ask-quick-one = quick-one x v (route o s γ) (tree o s γ)

    ask-one : Outcome (Nat × Nat)
    ask-one = whole-one x v (route o s γ) (tree o s γ)

    verdict-alone : Verdict
    verdict-alone = alone x v (route o s γ) (tree o s γ)
