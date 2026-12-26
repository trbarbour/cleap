{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A, what runs: CA20F's user with a third list for the solver. It has the sum's
-- keys, and in front of them the first key of all draws. That is one key more at most. A
-- guard that can't hold is then announced about the same key as in CA19F.
module CA25A.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Report)
open import CA18B.Hints using (size)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA20F.Judge using (Verdict; it-is)
open import CA20F.Support using (support)
open import CA20F.Use using (Evidence; priced; report-with; from-one)

unless : Bool → ID → List ID → List ID
unless true  i ks = ks
unless false i ks = i ∷ ks

without : ID → List ID → List ID
without i []       = []
without i (j ∷ ks) = unless (sameID j i) j (without i ks)

-- The first key of the one list, and then the other list without it
led-by : List ID → List ID → List ID
led-by []      ks = ks
led-by (i ∷ _) ks = i ∷ without i ks

safe-keys : Point → List ID
safe-keys P = led-by (keys-of P) (support P)

module _ (k m : Nat) where

  safe-report : (t : Nat) (P : Point) → Report (size (safe-keys P)) (Nat × Nat)
  safe-report t P = report-with k m (safe-keys P) t P

  safe : Evidence → Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  safe v (hints-for t P) T = from-one k m (priced v P) (safe-report t P)
  safe v plain           T = answers (search m [] T) , it-is (status (search m [] T))

  ask-safe : (v : Evidence) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Supply → Envᴸ Δ → List (Nat × Nat) × Verdict
  ask-safe v o s γ = safe v (route o s γ) (tree o s γ)
