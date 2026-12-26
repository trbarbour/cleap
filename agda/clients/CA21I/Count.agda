{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21I, the part that runs. An alternative of CA19D may have a clause besides its
-- conditions: a common literal or a private one. The clause is cut into two cases that share
-- no completion: the common literal holds; or it doesn't, and the private one does. Each case
-- is an ordinary alternative, so CA20E counts it, with a factor of its own. No completion is
-- listed here, and there is no proof.
module CA21I.Count where

open import Kics.Base
open import Kics.Runtime using (Outcome ; search ; answers)
open import CA13H.Language using (Var ; Val ; Atom ; _is_ ; Problem)
open import CA13H.Brute using (passes ; flip)
open import CA15B.Program using (Lazy ; Partial ; none)
open import CA15B.Link using (Keys ; tree)
open import CA15D.Rows using (map)
open import CA18C.Spec using (Shown)
open import CA18H.Lists using (total)
open import CA19C.Noted using (Success ; noted)
open import CA19D.Spec using (Branch ; branch ; locals ; skip)
open import CA20E.Count using (Found) renaming (completions to completions-of)

-- "The common unknown is `if-common`, or the private one is `if-own`."
record Clause (m j : Nat) : Set where
  constructor _is_or_is_
  field
    common    : Var j
    if-common : Bool
    own       : Var m
    if-own    : Bool
open Clause public

record Loose (j : Nat) : Set where
  constructor loose
  field
    base   : Branch j
    clause : Maybe (Clause (locals base) j)
open Loose public

-- A private unknown in the larger context
near : (m : Nat) {j : Nat} → Var m → Var (m + j)
near (suc m) (inl _) = inl tt
near (suc m) (inr y) = inr (near m y)

common-is own-is : {m j : Nat} → Clause m j → Bool → Atom (m + j)
common-is {m} c b = skip m (common c) is b
own-is    {m} c b = near m (own c) is b

-- The clause itself, for one total row
holds : {m j : Nat} → Clause m j → Val (m + j) → Bool
holds {m} {j} c θ = passes (m + j) (common-is c (if-common c)) θ || passes (m + j) (own-is c (if-own c)) θ

------------------------------------------------------------------------
-- The cases

more : {j : Nat} (b : Branch j) → Problem (locals b + j) → Branch j
more (branch m cs) ds = branch m (ds ++ cs)

by-common by-own by-neither : {j : Nat} (b : Branch j) → Clause (locals b) j → Branch j
by-common  b c = more b (common-is c (if-common c) ∷ [])
by-own     b c = more b (common-is c (flip (if-common c)) ∷ own-is c (if-own c) ∷ [])
by-neither b c = more b (common-is c (flip (if-common c)) ∷ own-is c (flip (if-own c)) ∷ [])

cases missed : {j : Nat} → Loose j → List (Branch j)
cases  (loose b nothing)  = b ∷ []
cases  (loose b (just c)) = by-common b c ∷ by-own b c ∷ []
-- What the clause takes away
missed (loose b nothing)  = []
missed (loose b (just c)) = by-neither b c ∷ []

------------------------------------------------------------------------
-- Answers of the runtime

Leaf⁺ : Nat → Nat → Set
Leaf⁺ n k = Shown n k × Loose (k + n)

Search⁺ : Nat → Nat → Set
Search⁺ n k = Lazy n (Leaf⁺ n k)

Found⁺ : Nat → Nat → Set
Found⁺ n k = Success n (Leaf⁺ n k)

runtime⁺ : (n k : Nat) → Keys n → Nat → Search⁺ n k → Outcome (Found⁺ n k)
runtime⁺ n k key f t = search f [] (tree n key (noted n (none n) t))

with-branch : {n k : Nat} → Found⁺ n k → Branch (k + n) → Found n k
with-branch (σ , (s , _)) b = σ , (s , b)

loose-of : {n k : Nat} → Found⁺ n k → Loose (k + n)
loose-of (_ , (_ , l)) = l

-- The answer without its clause
without-clause : {n k : Nat} → Found⁺ n k → Found n k
without-clause z = with-branch z (base (loose-of z))

count count-missed : (n k : Nat) → Problem k → Found⁺ n k → Nat
count        n k cs z = total (λ b → completions-of n k cs (with-branch z b)) (cases (loose-of z))
count-missed n k cs z = total (λ b → completions-of n k cs (with-branch z b)) (missed (loose-of z))

by-tag⁺ : (n k : Nat) → Problem k → List (Found⁺ n k) → List (Partial n × Nat)
by-tag⁺ n k cs = map λ z → fst z , count n k cs z

-- What is delivered at this fuel
counted-now : (n k : Nat) → Keys n → Nat → Problem k → Search⁺ n k → Nat
counted-now n k key f cs t = total (count n k cs) (answers (runtime⁺ n k key f t))
