{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20A, closed runs of the client with results written by hand.
module CA20A.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; status)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA15E.Prune using (walked)
open import CA18B.Payment using (pruned)
open import CA19G.Tools using (Result; result)
open import CA20A.Client

-- Pay 4 with at most four ones and two twos: enough fuel, and one unit too few. The status
-- changes and the payments don't.
boundary : (fast 4 4 2 99 6 ≡ result ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
         × (fast 4 4 2 99 5 ≡ result ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut)
boundary = refl , refl

no-coins : (fast 0 0 0 99 0 ≡ result ((0 , 0) ∷ []) exhausted) × (fast 1 0 0 99 0 ≡ result [] exhausted)
no-coins = refl , refl

no-payment : (fast 9 4 2 99 6 ≡ result [] exhausted) × (fast 9 4 2 99 5 ≡ result [] cut)
no-payment = refl , refl

-- The bounds are far too high for `refl` to search. The status needs no search.
large-status : settled-status (fast 241 120 60 99 90) ≡ cut
large-status = refl

-- What the walk knows of itself is not the status: a subtree that was skipped may be cut.
-- Here all of 9 is refuted at the root. So the walked part is finished, with any fuel.
skipped-unseen : (walked (pruned 9 4 2 99 5) ≡ exhausted) × (status (outcome-of tied 9 4 2 5) ≡ cut)
skipped-unseen = refl , refl

controls-too : (reference-first 4 4 2 99 5 ≡ fast 4 4 2 99 5) × ((settlement-first 4 4 2 99 5 ≡ fast 4 4 2 99 5) × (walk-again 4 4 2 99 5 ≡ fast 4 4 2 99 5))
controls-too = refl , refl , refl
