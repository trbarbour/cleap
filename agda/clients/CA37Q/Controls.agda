{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q, closed cases, each computed by Agda. No other module imports this one.
module CA37Q.Controls where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is; y-below-x)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36B.Guard using (target-only; when-decided)
open import CA37A.Select using (names; guard; no-route)
open import CA37Q.Caller
open import CA37Q.Wide

user : (r : Request) (b t c fuel : Nat) → Reply
user = ask 9 all-on []

------------------------------------------------------------------------
-- 1. The route: names, a written guard, a guard beside the request, or none

routes : (wide (x-differs 1 ∷ []) 2 ≡ names ((x-is 1 , no) ∷ [])) × (wide (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 ≡ guard 1 1 ((y-below-x 1 , no) ∷ []))
       × (wide (y-differs 1 ∷ []) 2 ≡ guard 1 1 ((y-below-x 1 , no) ∷ [])) × (wide (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 ≡ no-route)
routes = refl , refl , refl , refl

-- Only the last pair can be the guard here: the others are wanted.
last-pair : wide (y-differs 2 ∷ []) 2 ≡ guard 2 2 []
last-pair = refl

------------------------------------------------------------------------
-- 2. The rule, at its edge

rule : (chosen 15 ≡ ordinary) × (chosen 16 ≡ solving when-decided)
rule = refl , refl

------------------------------------------------------------------------
-- 3. Replies

replies : (user (y-differs 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])) × (user (y-differs 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ []))
        × (user (x-equals 0 ∷ x-equals 1 ∷ []) 2 4 0 9 ≡ complete []) × (user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported)
replies = refl , refl , refl , refl

-- A cut is a cut with every strategy.
by : Strategy → Reply
by σ = ask-by 9 all-on [] σ (y-differs 1 ∷ []) 2 7 1 3

cut-alike : (by ordinary ≡ incomplete ((4 , 0) ∷ [])) × (by (solving target-only) ≡ incomplete ((4 , 0) ∷ [])) × (by (solving when-decided) ≡ incomplete ((4 , 0) ∷ []))
cut-alike = refl , refl , refl
