{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K, closed cases with results written by hand, and refuted stronger claims. With
-- p = 0 the coin is worth 2. For 4 with bounds 4 and 2 the generated search has (4 , 0) at
-- price 3, and (2 , 1) and (0 , 2) at price 5.
module CA28K.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (answers; outcome; cut; exhausted)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA24G.Price using (price)
open import CA28K.Check
open import CA28K.Right using (at)

four : result tied 4 4 2 5 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut
four = refl

why : (fuel i : Nat) → Nat × Nat → Maybe Fault
why = fault 0 4 4 2

-- Each row at its number
right : (why 5 0 (4 , 0) ≡ nothing) × ((why 5 1 (2 , 1) ≡ nothing) × (why 5 2 (0 , 2) ≡ nothing))
right = refl , refl , refl

-- A payment that the fuel pays for, at the number of its neighbour and past the end
wrong-place : (why 5 0 (2 , 1) ≡ just wrong-rank) × ((why 5 2 (2 , 1) ≡ just wrong-rank) × (why 5 3 (0 , 2) ≡ just wrong-rank))
wrong-place = refl , refl , refl

-- The right place, and one unit of fuel too little
too-little : (why 4 1 (2 , 1) ≡ just too-dear) × ((why 4 0 (4 , 0) ≡ nothing) × (answers (result tied 4 4 2 4) ≡ (4 , 0) ∷ []))
too-little = refl , refl , refl

-- No payment of 4, and a payment outside the bounds
no-payment : (why 5 1 (3 , 1) ≡ just wrong-sum) × (fault 0 4 4 1 5 2 (0 , 2) ≡ just out-of-range)
no-payment = refl , refl

-- The first row needn't have 0 coins: 7 with three ones begins with two twos.
later-start : (answers (result tied 7 3 5 8) ≡ (3 , 2) ∷ (1 , 3) ∷ []) × ((fault 0 7 3 5 8 0 (3 , 2) ≡ nothing) × (fault 0 7 3 5 8 2 (3 , 2) ≡ just wrong-rank))
later-start = refl , refl , refl

-- A coin worth 3, no solution, and a target of 0
others : (checks 1 6 6 2 8 0 ((6 , 0) ∷ (3 , 1) ∷ (0 , 2) ∷ []) ≡ true) × ((none-at 0 3 0 1 9 0 ≡ true) × (check 0 0 1 1 2 0 (0 , 0) ≡ true))
others = refl , refl , refl

-- A million rows are not made to check one.
far : (fault 0 2000000 2000000 1000000 3000000 999999 (2 , 999999) ≡ nothing) × (fault 0 2000000 2000000 1000000 3000000 999998 (2 , 999999) ≡ just wrong-rank)
far = refl , refl

------------------------------------------------------------------------
-- 1. "It is enough that each row is a payment within the fuel." Then a row can be there twice
-- and replace its neighbour. The length is right, and so is every single row.

payment-only : Nat × Nat → Bool
payment-only v = pays-target 0 4 4 2 5 v && (keeps-bounds 0 4 4 2 5 v && (price 4 2 v ≤ᵇ 5))

each-payment : List (Nat × Nat) → Bool
each-payment []       = true
each-payment (v ∷ vs) = payment-only v && each-payment vs

twice : (each-payment ((4 , 0) ∷ (4 , 0) ∷ (0 , 2) ∷ []) ≡ true) × ((checks 0 4 4 2 5 0 ((4 , 0) ∷ (4 , 0) ∷ (0 , 2) ∷ []) ≡ false)
      × (checks 0 4 4 2 5 0 ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) ≡ true))
twice = refl , refl , refl

-- 2. "All rows are right, so the reply is." The first row alone passes, and two are missing.

rows-are-enough : ((t b c fuel : Nat) (vs : List (Nat × Nat)) → checks 0 t b c fuel 0 vs ≡ true → vs ≡ answers (result tied t b c fuel)) → ⊥
rows-are-enough h = short (cong second (h 4 4 2 5 ((4 , 0) ∷ []) refl))
  where
  second : List (Nat × Nat) → Bool
  second (_ ∷ _ ∷ _) = true
  second _           = false
  short : false ≡ true → ⊥
  short ()

missing-seen : (check-reply 0 4 4 2 5 0 ((4 , 0) ∷ []) cut ≡ false) × (check-reply 0 4 4 2 5 0 ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut ≡ true)
missing-seen = refl , refl

-- 3. "With all rows there the status is known." At fuel 5 and at fuel 6 the rows are the same.

same-rows : (check-reply 0 4 4 2 5 0 ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted ≡ false) × (check-reply 0 4 4 2 6 0 ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted ≡ true)
same-rows = refl , refl

-- An empty range past the end is right, and so it says nothing about the start.
past-the-end : (check-reply 0 4 4 2 5 7 [] cut ≡ true) × (check-reply 0 4 4 2 5 2 [] cut ≡ false)
past-the-end = refl , refl

numbered : at 1 (answers (result tied 4 4 2 5)) ≡ just (2 , 1)
numbered = refl
