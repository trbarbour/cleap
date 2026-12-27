{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A, closed cases, each computed by Agda and none by the theorem: the family at
-- its first budgets, its neighbours, and a budget of 1.
module CA27A.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import Meaning.Demand using (_⊗_; nat; Exp)
open import CA15E.Prune using (Told; not-known; visits; looked) renaming (it-is to told-is)
import CA19F.Package as Draws
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel; no-evidence)
open import CA20F.Support using (support)
open import CA20F.Use using (none; all-draws; the-sum's)
import CA20F.Use as Short
open import CA25A.Controls using (given)
open import CA25A.Queries using (late-offer; late-twice-offer)
open import CA27A.Family using (at-guard)
open import CA27A.Right

-- What the users tell at the budget `k` with fuel one: CA19F, and then the shorter list
-- with the evidence of all draws, with the sum's, and with none
verdicts : (k l : Nat) → Told × Verdict × Verdict × Verdict
verdicts k l = snd (Draws.ask-quick k 1 late-offer [] γ) , short all-draws , short the-sum's , short none
  where
  γ = given 1 l 2
  short = λ v → snd (Short.ask-quick k 1 v late-offer [] γ)

part both-cut both-unknown both-exhausted : Told × Verdict × Verdict × Verdict
part           = told-is cut , unknown too-little-fuel , unknown too-little-fuel , unknown no-evidence
both-cut       = told-is cut , it-is cut , it-is cut , it-is cut
both-unknown   = not-known , unknown too-little-fuel , unknown too-little-fuel , unknown no-evidence
both-exhausted = told-is exhausted , it-is exhausted , it-is exhausted , unknown no-evidence

------------------------------------------------------------------------
-- 1. A budget of 2: every length up to 4

length-one : verdicts 2 1 ≡ both-unknown
length-one = refl

length-two : verdicts 2 2 ≡ part
length-two = refl

length-three : verdicts 2 3 ≡ both-cut
length-three = refl

length-four : verdicts 2 4 ≡ both-cut
length-four = refl

-- The same length with one step of the budget less and more
budgets-beside : (verdicts 1 2 ≡ both-cut) × (verdicts 3 2 ≡ both-unknown)
budgets-beside = refl , refl

-- The next member, and its neighbours
budget-three : (verdicts 3 3 ≡ both-unknown) × (verdicts 3 4 ≡ part) × (verdicts 3 5 ≡ both-cut)
budget-three = refl , refl , refl

------------------------------------------------------------------------
-- 2. The work is the same: 5k constraints. The shorter list visits one node less.

work : (k l : Nat) → (Nat × Nat) × (Nat × Nat)
work k l = (visits draws , looked draws) , (visits short , looked short)
  where
  draws = Draws.report-at k 1 1 (at-guard l)
  short = Short.report-on k 1 1 (at-guard l)

same-work : (work 2 2 ≡ ((3 , 10) , (2 , 10))) × (work 3 4 ≡ ((3 , 15) , (2 , 15))) × (work 4 6 ≡ ((3 , 20) , (2 , 20)))
same-work = refl , refl , refl

------------------------------------------------------------------------
-- 3. A budget of 1. The family has length 0 there, and that number is just 0: no key is
-- open, and whoever has evidence knows that the search ends. Another query is needed, which reads
-- `x` twice (CA25A).

no-choice : (Critical 0 1) × (verdicts 1 0 ≡ both-exhausted)
no-choice = refl , refl

every-length : (verdicts 1 1 ≡ both-cut) × (verdicts 1 3 ≡ both-cut)
every-length = refl , refl

read-twice : (snd (Draws.ask-quick 1 1 late-twice-offer [] (given 3 1 2)) ≡ told-is cut) × (snd (Short.ask-quick 1 1 all-draws late-twice-offer [] (given 3 1 2)) ≡ unknown too-little-fuel)
read-twice = refl , refl

------------------------------------------------------------------------
-- 4. The theorem at a budget that no case above has

far : Parts 17 9
far = critical 17 9 refl

far-neighbours : _ × _
far-neighbours = shorter 16 9 _ , longer 18 9 _
