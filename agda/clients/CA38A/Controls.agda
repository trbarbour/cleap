{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38A, closed cases, each computed by Agda. No other module imports this one.
module CA38A.Controls where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36B.Guard using (target-only; when-decided)
open import CA37Q.Caller
open import CA38A.Rule

-- With x up to 2 and z = 0 the sum is x + 2 y + 1. (1, 1) and no other pair makes 4, and (0, 0) makes 1. 8 is too much.
counted : (open-pairs 2 4 0 ≡ 1) × (open-pairs 2 1 0 ≡ 1) × (open-pairs 2 8 0 ≡ 0) × (open-pairs 2 7 2 ≡ 6)
counted = refl , refl , refl , refl

-- The target decides, where CA37Q's rule sees no difference: x up to 2, z up to 2. Near the end the solver is picked.
by-target : (aimed 2 7 2 ≡ ordinary) × (aimed 2 13 2 ≡ solving target-only) × (chosen 2 ≡ ordinary)
by-target = refl , refl , refl

-- CA37Q's rule turns at 16, and this one doesn't.
at-the-edge : (chosen 15 ≡ ordinary) × (chosen 16 ≡ solving when-decided) × (aimed 2 20 15 ≡ solving target-only) × (aimed 20 40 15 ≡ ordinary) × (aimed 20 40 16 ≡ ordinary)
at-the-edge = refl , refl , refl , refl , refl

user : (k : Nat) (r : Request) (b t c fuel : Nat) → Reply
user k = ask-aimed k all-on []

replies : (user 9 (y-differs 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])) × (user 9 (y-differs 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ []))
        × (user 0 (y-differs 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])) × (user 9 (x-equals 0 ∷ x-equals 1 ∷ []) 2 4 0 9 ≡ complete [])
        × (user 9 (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported)
replies = refl , refl , refl , refl , refl
