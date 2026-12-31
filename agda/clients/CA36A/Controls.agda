{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36A, what the selection changes, computed by Agda. No other module imports this one.
-- `before` is CA35Q's caller, `user` the one of this step.
module CA36A.Controls where

open import Kics.Base
open import Kics.Bag using (each)
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported) renaming (ask to ask-first)
open import CA36A.Caller
open import CA36A.Select
open import CA36A.Same

user before : (r : Request) (b t c fuel : Nat) → Reply
user   = ask 9 all-on []
before = ask-first 9 all-on []

------------------------------------------------------------------------
-- 1. The order

-- The smallest one for a request that something meets: x at most 2 and two exclusions.
order : (before (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])) × (before (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ unsupported)
      × (user   (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])) × (user   (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
order = refl , refl , refl , refl

-- Where nothing meets the request, x at most 0 is enough.
order-at-0 : (before (not-both 0 0 ∷ not-both 1 0 ∷ []) 0 1 0 9 ≡ complete []) × (before (not-both 1 0 ∷ not-both 0 0 ∷ []) 0 1 0 9 ≡ unsupported)
           × (user   (not-both 1 0 ∷ not-both 0 0 ∷ []) 0 1 0 9 ≡ complete [])
order-at-0 = refl , refl , refl

-- All 36 requests with two exclusions, at x up to 2
private
  pairs : List (Nat × Nat)
  pairs = (0 , 0) ∷ (1 , 0) ∷ (1 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ (2 , 2) ∷ []

  two : (Nat × Nat) → (Nat × Nat) → Request
  two (a , b) (c , d) = not-both a b ∷ not-both c d ∷ []

  first-refuses any-refuses : Request → Bool
  first-refuses r = by (plan r 2)
    where
    by : Plan r 2 → Bool
    by (no-way _) = true
    by _          = false
  any-refuses r = by (select r 2)
    where
    by : Selected r 2 → Bool
    by (inl _) = false
    by (inr _) = true

  if-so : Bool → Request → List Request
  if-so true  r = r ∷ []
  if-so false r = []

  refused-by : (Request → Bool) → List Request
  refused-by f = each pairs λ p → each pairs λ q → if-so (f (two p q)) (two p q)

  size : {A : Set} → List A → Nat
  size []      = 0
  size (_ ∷ l) = suc (size l)

sweep : (size (refused-by first-refuses) ≡ 14) × (refused-by any-refuses ≡ two (1 , 0) (2 , 2) ∷ two (2 , 2) (1 , 0) ∷ [])
sweep = refl , refl

------------------------------------------------------------------------
-- 2. Copies

copies : (before (not-both 1 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ unsupported) × (user (not-both 1 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ user (not-both 1 1 ∷ []) 2 7 0 9)
       × (user (not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
copies = refl , refl , refl

------------------------------------------------------------------------
-- 3. Little fuel, no rows, contradictory, and still refused: four replies

little-fuel : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])
little-fuel = refl

no-rows : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 4 0 9 ≡ complete []
no-rows = refl

-- No x is both 1 and 2. That has no names, and no exclusion makes the difference.
contradictory : (user (x-equals 1 ∷ x-equals 2 ∷ []) 2 4 0 9 ≡ unsupported) × (user (x-equals 1 ∷ x-equals 2 ∷ not-both 1 1 ∷ []) 2 4 0 9 ≡ unsupported)
contradictory = refl , refl

-- A contradiction that one guard completes: x is 2 and y is 2, but not both.
guarded-away : user (x-equals 2 ∷ y-equals 2 ∷ not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ complete []
guarded-away = refl

-- Two branches with an exclusion each
still-refused : (user (not-both 2 2 ∷ not-both 3 3 ∷ []) 3 4 0 9 ≡ unsupported) × (user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported)
still-refused = refl , refl
