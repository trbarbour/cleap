{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, closed runs of the query with the fee, with results written by hand. There are
-- at most four ones and two twos, so the price is six. The target includes the fee of one.
module CA20M.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; outcome; status; search)
open import CA18B.Fee using (tree-of)
open import CA18B.Syntax using (Guard)
open import CA18B.Payment using (payment)
open import CA18B.Fee using (fee)
open import CA19G.Tools using (result)
open import CA19H.Rule using (rule)
open import CA20M.Asked
open import CA20M.Client

fee-of : (t b c m : Nat) → Outcome (Nat × Nat)
fee-of t b c m = search m [] (tree-of t b c)

certified : (asks-both roles (Guard.sum fee) ≡ true) × (asks-both roles (Guard.sum payment) ≡ true)
certified = refl , refl

-- Below the fee nothing can be paid. The fuel decides about the status all the same.
below-the-fee : (with-fee 0 4 2 99 6 ≡ result [] exhausted) × ((with-fee 0 4 2 99 5 ≡ result [] cut) × (fee-of 0 4 2 5 ≡ outcome [] cut))
below-the-fee = refl , refl , refl

-- The fee alone
fee-only : (with-fee 1 4 2 99 6 ≡ result ((0 , 0) ∷ []) exhausted) × (with-fee 1 0 0 99 0 ≡ result ((0 , 0) ∷ []) exhausted)
fee-only = refl , refl

-- Four ones, two twos and the fee make nine. One unit short, only the status tells.
highest : (with-fee 9 4 2 99 6 ≡ result ((4 , 2) ∷ []) exhausted) × (with-fee 9 4 2 99 5 ≡ result ((4 , 2) ∷ []) cut)
highest = refl , refl

-- Ten can't be reached.
too-high : (with-fee 10 4 2 99 6 ≡ result [] exhausted) × ((with-fee 10 4 2 99 5 ≡ result [] cut) × (fee-of 10 4 2 5 ≡ outcome [] cut))
too-high = refl , refl , refl

-- At the boundary, and one unit short. Here the last unit also buys a payment.
boundary : (with-fee 4 4 2 99 6 ≡ result ((1 , 1) ∷ (3 , 0) ∷ []) exhausted)
         × ((with-fee 4 4 2 99 5 ≡ result ((3 , 0) ∷ []) cut) × (fee-of 4 4 2 5 ≡ outcome ((3 , 0) ∷ []) cut))
boundary = refl , refl , refl

-- The solver has no budget: more is walked, and the outcome is the same.
no-budget : with-fee 4 4 2 0 5 ≡ with-fee 4 4 2 99 5
no-budget = refl

-- Far too large to search here. The status needs no search.
status-of : Pay → Status
status-of (result _ s) = s

large-status : (status-of (with-fee 242 120 60 99 179) ≡ cut) × (status-of (with-fee 242 120 60 99 180) ≡ exhausted)
large-status = refl , refl
