{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20E, the part that runs. The runtime's answers bring their regions (CA19C), and
-- each answer brings an alternative with bits of its own (CA19D). An answer's completions
-- are counted after its own bits are gone: the rows that are left (CA19E's `weight`),
-- times one factor that belongs to this answer. No completion is listed. No proof is here.
module CA20E.Count where

open import Kics.Base
open import Kics.Runtime using (Outcome ; search ; answers)
open import CA13H.Language using (Problem)
open import CA15B.Program using (Partial ; none)
open import CA15B.Regions using (Path)
import CA15B.Regions
open import CA15B.Link using (Keys ; tree)
open import CA15B.Count using (twice^)
open import CA15D.Rows using (map)
open import CA15D.Answer using (Answer)
import CA15D.Answer
open import CA18H.Lists using (_*_ ; total)
open import CA19C.Noted using (Success ; noted)
open import CA19D.Spec using (Search ; Leaf)
open import CA19D.Hide using (Closed ; answered ; contradicted ; failed ; stopped ; entry ; narrow-closed ; removed)
open import CA19D.Counts using (left-open)
open import CA19E.Count using (weight)

-- One answer of the noted program: its region, what the caller sees, and its alternative
Found : Nat → Nat → Set
Found n k = Success n (Leaf n k)

-- The actual search. Nothing here is a model of it.
runtime : (n k : Nat) → Keys n → Nat → Search n k → Outcome (Found n k)
runtime n k key f t = search f [] (tree n key (noted n (none n) t))

as-path : {n k : Nat} → Found n k → Path n (Leaf n k)
as-path (σ , l) = σ , CA15B.Regions.answer l

------------------------------------------------------------------------
-- An answer without its own bits, narrowed by the caller

without-locals : (n k : Nat) → Problem k → Found n k → Closed n k
without-locals n k cs z = narrow-closed n k cs (removed (entry n k (as-path z)))

-- The rows of such an answer: one step for each unknown that is left
rows-left : {n k : Nat} → Closed n k → Nat
rows-left (answered _ (CA15D.Answer.answer m τ _)) = weight m τ
rows-left (contradicted _)                         = 0
rows-left (failed _)                               = 0
rows-left (stopped _ _ _)                          = 0

-- The factor of an answer: two for each bit of its own that its alternative leaves open
own-factor : {n k : Nat} → Found n k → Nat
own-factor (_ , (_ , b)) = twice^ (left-open b)

completions : (n k : Nat) → Problem k → Found n k → Nat
completions n k cs z = rows-left (without-locals n k cs z) * own-factor z

-- With the tag of its path, for each answer in the runtime's order
by-tag : (n k : Nat) → Problem k → List (Found n k) → List (Partial n × Nat)
by-tag n k cs = map λ z → fst z , completions n k cs z

all-completions : (n k : Nat) → Problem k → List (Found n k) → Nat
all-completions n k cs = total (completions n k cs)

-- What is delivered at this fuel. It is no statement about more fuel (`Fuel`).
delivered-now : (n k : Nat) → Keys n → Nat → Problem k → Search n k → Nat
delivered-now n k key f cs t = all-completions n k cs (answers (runtime n k key f t))
