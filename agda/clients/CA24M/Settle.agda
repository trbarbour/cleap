{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24M, what is measured: the landed routes of CA19F and CA20F behind one interface,
-- and two ways to settle a status that the quick verdict leaves unknown. The first asks the
-- landed functions one after the other, as a user of them must. The second keeps the report.
module CA24M.Settle where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Report; Skip; found; walked; skipped; Told; it-is; not-known)
open import CA18B.Hints using (size; key)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree; report-at) renaming (quick to quick-19; whole to whole-19)
open import CA20F.Judge using (Verdict; unknown; too-little-fuel; Priced; judge; finish) renaming (it-is to is-it)
open import CA20F.Use using (Evidence; priced; report-on) renaming (quick to quick-20; whole to whole-20)
import CA15E.Prune as Prune

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

data Client : Set where
  as-19F : Client
  as-20F : Evidence → Client

-- CA19F gives no reason. It always counts keys, so there was too little fuel.
from-told : Told → Verdict
from-told (it-is s) = is-it s
from-told not-known = unknown too-little-fuel

-- The status, once it is wanted: the verdict's, if it has one
final : Verdict → Status → Status
final (is-it s)   _ = s
final (unknown _) s = s

Three : Set
Three = List (Nat × Nat) × (Verdict × Status)

module _ (k m : Nat) where

  ----------------------------------------------------------------------
  -- The two landed functions, for either client

  quick-of : Client → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-of as-19F     r T = once (λ q → fst q , from-told (snd q)) (quick-19 k m r T)
  quick-of (as-20F v) r T = quick-20 k m v r T

  whole-of : Client → Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-of as-19F     r T = whole-19 k m r T
  whole-of (as-20F v) r T = whole-20 k m v r T

  ----------------------------------------------------------------------
  -- The answers, the verdict, and the status settled where the verdict is unknown

  -- First the quick question, and then the other one if it is needed
  asks-again : Client → Route → Tree (Nat × Nat) → Three
  asks-again c r T = once (λ q → fst q , snd q , final (snd q) (status (whole-of c r T))) (quick-of c r T)

  -- From one report. The verdict is made once too, and a known one is the status.
  together : List (Nat × Nat) → Outcome (Nat × Nat) → Verdict → Three
  together xs o v = xs , v , final v (status o)

  from-19 : (ks : List ID) → Report (size ks) (Nat × Nat) → Three
  from-19 ks R = once (together (found R) (Prune.finish (size ks) (key ks) k R)) (from-told (Prune.status-known (size ks) (key ks) k R))

  from-20 : {n : Nat} → Priced → Report n (Nat × Nat) → Three
  from-20 js R = once (together (found R) (finish js R)) (judge js R)

  from-search : Outcome (Nat × Nat) → Three
  from-search o = answers o , is-it (status o) , status o

  one-report : Client → Route → Tree (Nat × Nat) → Three
  one-report as-19F     (hints-for t P) T = once (from-19 (keys-of P)) (report-at k m t P)
  one-report (as-20F v) (hints-for t P) T = once (from-20 (priced v P)) (report-on k m t P)
  one-report as-19F     plain           T = once from-search (search m [] T)
  one-report (as-20F _) plain           T = once from-search (search m [] T)

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (c : Client) (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    ask-quick-of : List (Nat × Nat) × Verdict
    ask-quick-of = quick-of c (route o s γ) (tree o s γ)

    ask-of : Outcome (Nat × Nat)
    ask-of = whole-of c (route o s γ) (tree o s γ)

    ask-again ask-one-report : Three
    ask-again      = asks-again c (route o s γ) (tree o s γ)
    ask-one-report = one-report c (route o s γ) (tree o s γ)

------------------------------------------------------------------------
-- How many skipped subtrees the reference has to search, by the test that is made for each

owed : {n : Nat} {A : Set} → (Skip n A → Bool) → List (Skip n A) → Nat
owed test []       = 0
owed test (u ∷ us) = one (test u) (owed test us)
  where
  one : Bool → Nat → Nat
  one true  o = o
  one false o = suc o
