{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24S, the part that runs. CA23I cuts each case in two for every clause. Here clauses
-- with the same common bit are taken together: one cut for each different name, whatever sign
-- the literals have. If the bit is true, the clauses that want it false ask for their private
-- literals, and the other way round. All cases are for one alternative, so CA20E counts them.
-- No completion is listed here, and there is no proof.
module CA24S.Groups where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA13H.Brute using (same)
open import CA13H.Language using (Var ; Atom ; _is_ ; Problem)
open import CA15B.Link using (Keys)
open import CA15B.Program using (Partial)
open import CA15D.Rows using (map)
open import CA18H.Lists using (total)
open import CA19D.Spec using (Branch ; branch ; locals ; says ; skip)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; common ; if-common ; if-own ; own-is)
open import CA23I.Cases using (Mixed ; base ; clauses ; Found* ; Search* ; as-case ; mixed-of ; runtime*)

------------------------------------------------------------------------
-- The different common names of some clauses

same-name : {j : Nat} → Var j → Var j → Bool
same-name {suc j} (inl _) (inl _) = true
same-name {suc j} (inl _) (inr y) = false
same-name {suc j} (inr x) (inl _) = false
same-name {suc j} (inr x) (inr y) = same-name x y

listed : {j : Nat} → Var j → List (Var j) → Bool
listed x []       = false
listed x (y ∷ ys) = same-name x y || listed x ys

unless-listed : {j : Nat} → Bool → Var j → List (Var j) → List (Var j)
unless-listed true  x xs = xs
unless-listed false x xs = x ∷ xs

names : {m j : Nat} → List (Clause m j) → List (Var j)
names []       = []
names (c ∷ cs) = unless-listed (listed (common c) (names cs)) (common c) (names cs)

------------------------------------------------------------------------
-- What the clauses on one name ask of the private bits, if the name has the bit `b`

if-asked : {A : Set} → Bool → Bool → A → List A → List A
if-asked true  false a as = a ∷ as      -- on this name, and its common literal fails
if-asked true  true  a as = as
if-asked false _     a as = as

demands : {m j : Nat} → Var j → Bool → List (Clause m j) → Problem (m + j)
demands x b []       = []
demands x b (c ∷ cs) = if-asked (same-name x (common c)) (same (if-common c) b) (own-is c (if-own c)) (demands x b cs)

-- One cut for each name. Every case is a list of conditions on the same bits.
with-bit : (m : Nat) {j : Nat} → List (Clause m j) → Var j → Bool → Problem (m + j) → Problem (m + j)
with-bit m cs x b ds = skip m x is b ∷ (demands x b cs ++ ds)

problems : (m : Nat) {j : Nat} → List (Clause m j) → List (Var j) → Problem (m + j) → List (Problem (m + j))
problems m cs []       ds = ds ∷ []
problems m cs (x ∷ xs) ds = problems m cs xs (with-bit m cs x true ds) ++ problems m cs xs (with-bit m cs x false ds)

grouped : {j : Nat} (l : Mixed j) → List (Problem (locals (base l) + j))
grouped l = problems (locals (base l)) (clauses l) (names (clauses l)) (says (base l))

groups : {j : Nat} (l : Mixed j) → List (Branch j)
groups l = map (branch (locals (base l))) (grouped l)

------------------------------------------------------------------------
-- The runtime's answers are CA23I's.

count : (n k : Nat) → Problem k → Found* n k → Nat
count n k cs z = total (λ b → completions-of n k cs (as-case z b)) (groups (mixed-of z))

by-tag : (n k : Nat) → Problem k → List (Found* n k) → List (Partial n × Nat)
by-tag n k cs = map λ z → fst z , count n k cs z

counted-now : (n k : Nat) → Keys n → Nat → Problem k → Search* n k → Nat
counted-now n k key f cs t = total (count n k cs) (answers (runtime* n k key f t))
