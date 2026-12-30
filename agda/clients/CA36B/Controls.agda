{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B, small cases computed by Agda. x is at most 2 and z at most 2, unless said otherwise. A row
-- (x + y , z) pays the target x + 2y + 1 + 3z. The counts are the nodes touched, how often the exclusion
-- was asked, how often it was forced, and how often the solver refuted a branch.
-- No other module imports this one.
module CA36B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA15E.Prune using (found; walked)
open import CA15E.Sound using (nodes)
open import CA34A.Bundle using (y-at)
open import CA35A.Settling using (X; Y)
open import CA35B.Guarded using (except-at)
open import CA36B.Forced
open import CA36B.Guard
open import CA36B.Walk

ordinary : (b t c u v fuel : Nat) → Decisions → Outcome (Nat × Nat) × Nat
ordinary b t c u v m δ = search m δ (except-at [] b t c u v) , nodes m δ (except-at [] b t c u v)

ask : Help → (k b t c u v fuel : Nat) → Decisions → Outcome (Nat × Nat) × Counts
ask h k b t c u v m δ = ask-guard h k m [] b t c u v δ , counts-of (guard-made h k m [] b t c u v δ)

------------------------------------------------------------------------
-- 1. Target 4, without x = y = 1. The row (0 , 1) stays. `k` is the solver's budget.

only : Outcome (Nat × Nat)
only = outcome ((0 , 1) ∷ []) exhausted

all-nodes : ordinary 2 4 2 1 1 9 [] ≡ (only , 136)
all-nodes = refl

-- With budget 0 the solver refutes nothing. The exclusion is still seen.
budget-0 : (ask target-only 0 2 4 2 1 1 9 [] ≡ (only , counts 136 87 0 0)) × (ask when-decided 0 2 4 2 1 1 9 [] ≡ (only , counts 108 75 1 0))
budget-0 = refl , refl

budget-1 : (ask target-only 1 2 4 2 1 1 9 [] ≡ (only , counts 78 53 0 12)) × (ask when-decided 1 2 4 2 1 1 9 [] ≡ (only , counts 50 41 1 12))
budget-1 = refl , refl

budget-20 : (ask target-only 20 2 4 2 1 1 9 [] ≡ (only , counts 58 30 0 8)) × (ask when-decided 20 2 4 2 1 1 9 [] ≡ (only , counts 38 24 1 6))
          × (ask when-known 20 2 4 2 1 1 9 [] ≡ (only , counts 38 24 1 6))
budget-20 = refl , refl , refl

------------------------------------------------------------------------
-- 2. x is still unknown

-- The first question about y is answered, and x is open. Nothing is forced, so the search goes on.
y-first : Decisions
y-first = (y-at [] , false) ∷ []

x-open : (forced (X [] 2 4 2) (Y [] 2 4 2) 1 1 y-first ≡ false) × (ordinary 2 4 2 1 1 9 y-first ≡ (only , 81))
       × (ask when-decided 20 2 4 2 1 1 9 y-first ≡ (only , counts 25 14 1 3))
x-open = refl , refl , refl

-- x and z at most 1 and 0: only x = y = 1 pays 4, and the solver knows it before anything is decided.
-- So with its store the exclusion is forced at the root, and no node is touched. The decisions alone
-- don't force it.
at-the-root : (ordinary 1 4 0 1 1 9 [] ≡ (outcome [] exhausted , 18)) × (ask when-decided 20 1 4 0 1 1 9 [] ≡ (outcome [] exhausted , counts 3 5 1 2))
            × (ask when-known 20 1 4 0 1 1 9 [] ≡ (outcome [] exhausted , counts 0 2 1 0))
at-the-root = refl , refl , refl

-- With x at most 2 again only x = y = 1 pays 4. But the solver's ranges don't show that at the root. So
-- it's undecided there, and the search goes on until x is known.
not-at-the-root : (ordinary 2 4 0 1 1 9 [] ≡ (outcome [] exhausted , 42)) × (ask when-known 20 2 4 0 1 1 9 [] ≡ (outcome [] exhausted , counts 5 9 1 3))
not-at-the-root = refl , refl

------------------------------------------------------------------------
-- 3. Little fuel. The walked part alone can end while the ordinary search is cut: here the exclusion is
-- forced at the root, with no fuel at all. The status comes from the skipped subtree.

little-fuel : (ordinary 2 4 2 1 1 2 [] ≡ (outcome [] cut , 16)) × (ask when-decided 20 2 4 2 1 1 2 [] ≡ (outcome [] cut , counts 13 13 0 1))
little-fuel = refl , refl

unsettled : (walked (report-of (guard-made when-known 20 0 [] 1 4 0 1 1 [])) ≡ exhausted) × (ask-guard when-known 20 0 [] 1 4 0 1 1 [] ≡ outcome [] cut)
          × (search 0 [] (except-at [] 1 4 0 1 1) ≡ outcome [] cut)
unsettled = refl , refl , refl
