{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20H, closed cases of the repaired search, for CA18B's payment: what is reported,
-- and that Agda can't tell the unrepaired search from it.
module CA20H.Controls where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; exhausted; cut)
open import CA15E.Prune
open import CA15E.Sound using (begin)
open import CA18B.Syntax using (Guard)
open import CA18B.Hints using (size; key; hinted)
open import CA18B.Payment
open import CA20H.Unfolded
open import CA20H.Same
open import Kics.Types using (pairᴸ)

-- Answers, status of the walk, number of skipped subtrees, nodes, constraints
number-of : {A : Set} → List A → Nat
number-of []       = 0
number-of (_ ∷ xs) = suc (number-of xs)

summary : {n : Nat} {A : Set} → Report n A → List A × (Nat × (Nat × Nat))
summary R = found R , number-of (skipped R) , visits R , looked R

-- Refuted before any node: 4 ones and 2 twos can't pay 9.
no-visit : (summary (pruned 9 4 2 99 6) ≡ ([] , 1 , 0 , 2)) × (settled-report 9 4 2 99 6 ≡ outcome [] exhausted) × (settled-report 9 4 2 99 3 ≡ outcome [] cut)
no-visit = refl , refl , refl

-- A search with answers and with skipped subtrees
three-ways : (found (pruned 4 4 2 99 6) ≡ (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) × (settled-report 4 4 2 99 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
           × (settled-report 4 4 2 99 5 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut)
three-ways = refl , refl , refl

-- The search as it was gives the same for every payment, budget and fuel. So no theorem
-- about reports shows the repetition, and it has to be counted.
module _ (t b c k m : Nat) where
  private
    ks = keys-of b c
    h  = hinted (Guard.sum payment) t (numbers t b c) (pairᴸ (ones b) (twos c)) ks

  not-told-apart : pruned t b c k m ≡ beginᵁ (size ks) (key ks) k m h
  not-told-apart = report-same (size ks) (key ks) k m h

  settled-not-told-apart : settled-report t b c k m ≡ finishᵁ (size ks) (key ks) k (beginᵁ (size ks) (key ks) k m h)
  settled-not-told-apart = outcome-same (size ks) (key ks) k m h
