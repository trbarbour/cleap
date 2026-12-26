{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26O, closed cases, on the landed queries of CA19F, CA20F and CA25A. The arguments
-- were found by a search in Python. What is told was computed by Agda and is recorded here.
module CA26O.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; not-known; Skip; skipped) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point)
open import CA19F.Package using (Offer; Route; hints-for; plain; route)
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer; weighed-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Support using (support)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
open import CA22O.Use using (Indexes; indexes)
open import CA23Q.Use using (ask-quick-one)
open import CA25A.Queries using (late-offer; late-twice-offer; early-offer; spare-offer; shown-offer)
open import CA25A.Use using (led-by; safe-report)
open import CA26O.Use
open import CA26O.Right

four : Nat → Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
four t u b c = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c

three : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
three t n a = ((tt , numᴸ t) , numᴸ n) , numᴸ a

neither both-of-them : Indexes
neither      = indexes false false
both-of-them = indexes true true

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (γ : Envᴸ Δ) where

  -- CA19F. Then CA23Q, and the client with one key more, each with all draws and with the
  -- sum's keys as evidence.
  told : Told × (Verdict × Verdict) × (Verdict × Verdict)
  told = snd (Landed.ask-quick k m o [] γ) , (short all-draws , short the-sum's) , (led all-draws , led the-sum's)
    where
    short led : Evidence → Verdict
    short v = snd (ask-quick-one k m both-of-them v o [] γ)
    led   v = snd (ask-quick-led k m both-of-them v o [] γ)

little : Verdict
little = unknown too-little-fuel

------------------------------------------------------------------------
-- 1. CA23Q loses a status that CA19F knows, with either evidence. One key more keeps it.

kept-two : told 2 1 late-offer (three 1 2 2) ≡ (told-is cut , (little , little) , (it-is cut , it-is cut))
kept-two = refl

kept-one : told 1 1 late-twice-offer (three 3 1 2) ≡ (told-is cut , (little , little) , (it-is cut , it-is cut))
kept-one = refl

-- The first key of all draws isn't one of the sum's, so the solver has a key more than the
-- evidence counts.
kept-spare : told 2 1 spare-offer (three 1 2 2) ≡ (told-is cut , (little , little) , (it-is cut , it-is cut))
kept-spare = refl

------------------------------------------------------------------------
-- 2. The exact reply and the improved one. With `w` unused, all draws are eight keys and
-- the sum's are six.

exact-and-improved : told 99 6 wider-offer (four 4 2 4 2) ≡ (not-known , (little , it-is exhausted) , (little , it-is exhausted))
exact-and-improved = refl

-- One unit of fuel less, or two more
one-less : told 99 5 wider-offer (four 4 2 4 2) ≡ (not-known , (little , little) , (little , little))
one-less = refl

two-more : told 99 8 wider-offer (four 4 2 4 2) ≡ (told-is exhausted , (it-is exhausted , it-is exhausted) , (it-is exhausted , it-is exhausted))
two-more = refl

no-evidence-asked : snd (ask-quick-led 99 8 both-of-them none wider-offer [] (four 4 2 4 2)) ≡ unknown no-evidence
no-evidence-asked = refl

------------------------------------------------------------------------
-- 3. It is never behind CA19F, but it can be behind CA23Q. Here the shorter list refutes
-- less, walks into a cut, and so knows it. CA19F doesn't know it either.

behind-the-short-one : told 1 1 late-twice-offer (three 5 1 2) ≡ (not-known , (it-is cut , it-is cut) , (little , little))
behind-the-short-one = refl

------------------------------------------------------------------------
-- 4. A sum without keys. The solver has the key of the unused draw, and with it refutes the
-- guard at once. No key is counted, so no fuel is needed.

empty : told 1 0 wider-offer (four 1 3 0 0) ≡ (not-known , (it-is exhausted , it-is exhausted) , (little , it-is exhausted))
empty = refl

on-point : {A : Set} → A → ((t : Nat) (P : Point) → A) → Route → A
on-point a f (hints-for t P) = f t P
on-point a f plain           = a

-- How many keys the solver has and the evidence counts, and the fuel at each skipped subtree
solver-and-skips : (k m : Nat) → Route → Nat × Nat × List Nat
solver-and-skips k m = on-point (0 , 0 , []) λ t P → size (led-by (leader false P) (support P)) , size (support P) , fuels (skipped (safe-report k m t P))
  where
  fuels : {n : Nat} → List (Skip n (Nat × Nat)) → List Nat
  fuels []       = []
  fuels (u ∷ us) = Skip.fuel u ∷ fuels us

empty-skips : solver-and-skips 1 0 (route wider-offer [] (four 1 3 0 0)) ≡ (1 , 0 , 0 ∷ [])
empty-skips = refl

empty-by-theorem : Σ Status λ w → snd (ask-quick-led 1 0 neither the-sum's wider-offer [] (four 1 3 0 0)) ≡ it-is w
empty-by-theorem = empty-sum 1 0 wider-offer [] (four 1 3 0 0) neither _ _ refl refl

-- No draw has a key at all.
no-keys : told 1 0 wider-offer (four 1 0 0 0) ≡ (told-is exhausted , (it-is exhausted , it-is exhausted) , (it-is exhausted , it-is exhausted))
no-keys = refl

------------------------------------------------------------------------
-- 5. The first key is the first one that doesn't come again.

a b c : ID
a = false ∷ []
b = true ∷ []
c = true ∷ true ∷ []

leaders : (leader-of (a ∷ b ∷ c ∷ []) ≡ a ∷ []) × (leader-of (a ∷ b ∷ a ∷ c ∷ []) ≡ b ∷ []) × (leader-of (a ∷ b ∷ a ∷ b ∷ []) ≡ a ∷ []) × (leader-of [] ≡ [])
leaders = refl , refl , refl , refl

------------------------------------------------------------------------
-- 6. The theorems at a closed case

by-theorem : snd (ask-quick-led 2 1 neither the-sum's late-offer [] (three 1 2 2)) ≡ it-is cut
by-theorem = nothing-lost 2 1 late-offer [] (three 1 2 2) neither cut refl

in-general : (k m : Nat) (γ : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)) (x : Indexes) (w : Status)
           → snd (Landed.ask-quick k m late-offer [] γ) ≡ told-is w → snd (ask-quick-led k m x the-sum's late-offer [] γ) ≡ it-is w
in-general k m γ = nothing-lost k m late-offer [] γ
