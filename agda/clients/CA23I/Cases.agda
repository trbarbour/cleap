{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23I, the part that runs. An alternative may have several clauses, each one a common
-- literal or a private one, and they may name the same private bit. Each clause cuts a case in
-- two, by its common literal. In a case all private literals that are still asked for are
-- conditions of ONE ordinary alternative, so CA20E counts them together and not clause by
-- clause. No completion is listed here, and there is no proof.
module CA23I.Cases where

open import Kics.Base
open import Kics.Runtime using (Outcome ; search ; answers)
open import CA13H.Language using (Problem ; Val)
open import CA15B.Program using (Lazy ; Partial ; none)
open import CA15B.Link using (Keys ; tree)
open import CA15D.Rows using (map)
open import CA18C.Spec using (Shown)
open import CA18H.Lists using (total)
open import CA19C.Noted using (Success ; noted)
open import CA19D.Spec using (Branch ; locals)
open import CA20E.Count using (Found) renaming (completions to completions-of)
open import CA21I.Count using (Clause ; holds ; by-common ; by-own)

record Mixed (j : Nat) : Set where
  constructor mixed
  field
    base    : Branch j
    clauses : List (Clause (locals base) j)
open Mixed public

-- All clauses, for one total row
holds-all : {m j : Nat} → List (Clause m j) → Val (m + j) → Bool
holds-all []       θ = true
holds-all (c ∷ cs) θ = holds c θ && holds-all cs θ

------------------------------------------------------------------------
-- The cases. The base keeps its private bits, so the later clauses still fit.

cases : {j : Nat} (b : Branch j) → List (Clause (locals b) j) → List (Branch j)
cases b []       = b ∷ []
cases b (c ∷ cs) = cases (by-common b c) cs ++ cases (by-own b c) cs

------------------------------------------------------------------------
-- Answers of the runtime

Leaf* : Nat → Nat → Set
Leaf* n k = Shown n k × Mixed (k + n)

Search* : Nat → Nat → Set
Search* n k = Lazy n (Leaf* n k)

Found* : Nat → Nat → Set
Found* n k = Success n (Leaf* n k)

runtime* : (n k : Nat) → Keys n → Nat → Search* n k → Outcome (Found* n k)
runtime* n k key f t = search f [] (tree n key (noted n (none n) t))

as-case : {n k : Nat} → Found* n k → Branch (k + n) → Found n k
as-case (σ , (s , _)) b = σ , (s , b)

mixed-of : {n k : Nat} → Found* n k → Mixed (k + n)
mixed-of (_ , (_ , l)) = l

count : (n k : Nat) → Problem k → Found* n k → Nat
count n k cs z = total (λ b → completions-of n k cs (as-case z b)) (cases (base (mixed-of z)) (clauses (mixed-of z)))

by-tag* : (n k : Nat) → Problem k → List (Found* n k) → List (Partial n × Nat)
by-tag* n k cs = map λ z → fst z , count n k cs z

-- What is delivered at this fuel
counted-now : (n k : Nat) → Keys n → Nat → Problem k → Search* n k → Nat
counted-now n k key f cs t = total (count n k cs) (answers (runtime* n k key f t))
