{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B, the controls. A join that stops at the first cut gives the right status
-- and loses answers. One that puts the sides in the other order gives the right status
-- and the right number. So neither the status nor a count can stand for the outcome.
module CA11B.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA10C.Postponed using (postpone)
open import CA11B.Strict
open import CA11B.Trees
open import CA11B.Work

-- A tempting shortcut: `both cut _ = cut`, so why look at the right side?
hasty : {A : Set} → Outcome A → Outcome A → Outcome A
hasty (outcome xs cut)       _              = outcome xs cut
hasty (outcome xs exhausted) (outcome ys q) = outcome (xs ++ ys) q

hasty-status : {A : Set} (o p : Outcome A) → status (hasty o p) ≡ status (strictly o p)
hasty-status (outcome xs cut)       p = refl
hasty-status (outcome xs exhausted) p = refl

hasty-loses : answers (hasty (outcome (0 ∷ []) cut) (outcome (1 ∷ []) exhausted)) ≡ 0 ∷ []
hasty-loses = refl

waiting-keeps : answers (postpone (outcome (0 ∷ []) cut) (outcome (1 ∷ []) exhausted)) ≡ 0 ∷ 1 ∷ []
waiting-keeps = refl

-- The sides exchanged.
crossed : {A : Set} → Outcome A → Outcome A → Outcome A
crossed o p = outcome (answers p ++ answers o) (both (status o) (status p))

crossed-status : {A : Set} (o p : Outcome A) → status (crossed o p) ≡ status (strictly o p)
crossed-status o p = refl

------------------------------------------------------------------------
-- The model of the work on small trees: the status, the first answer, everything

Costs : Set
Costs = Nat × Nat × Nat

costs : Nat → Tree Nat → Costs
costs n t = for-status n [] t , for-first 1 n [] t , whole n [] t

full-costs : costs 3 (grow full 2) ≡ (15 , 4 , 15)
full-costs = refl

empty-costs : costs 3 (grow empty 2) ≡ (15 , 15 , 15)
empty-costs = refl

early-costs : costs 3 (grow early 2) ≡ (9 , 2 , 9)
early-costs = refl

late-costs : costs 3 (grow late 2) ≡ (9 , 9 , 9)
late-costs = refl

-- The same two sides. Only a cut on the left saves the status its right side.
cut-left-costs : costs 3 (grow cut-left 2) ≡ (4 , 9 , 13)
cut-left-costs = refl

cut-right-costs : costs 3 (grow cut-right 2) ≡ (11 , 4 , 13)
cut-right-costs = refl

-- The theorems, applied. An exhausted search is paid in full for its status.
full-status-costs-all : for-status 3 [] (grow full 2) ≡ whole 3 [] (grow full 2)
full-status-costs-all = exhausted-costs-all 3 [] (grow full 2) tt

absence-costs-all : for-first 1 3 [] (grow empty 2) ≡ whole 3 [] (grow empty 2)
absence-costs-all = none-left-costs-all 1 3 [] (grow empty 2) tt

cut-left-saves : (r : Tree Nat) → for-status 3 [] (choice [] (overrun 3 (left [])) r) ≡ 4
cut-left-saves r = cut-left-skips 2 [] [] (overrun 3 (left [])) r refl refl
