{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C, closed cases, each computed by Agda. x is at most 2, y at most x and z at most y. A row
-- (x , y) pays the target x + y + z.
module CA37C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (Answer; yes; no)
open import CA35C.Asked
import CA36C.Client as Landed
open import CA37C.Decide
open import CA37C.Rows

asked : Answers → Which → Nat → Maybe Answers
asked l w v = new-answers (decide l 2 w v)

------------------------------------------------------------------------
-- 1. Two answers where one isn't enough: x is at most 1, and y isn't 0. In the branch x = 0 there is
-- nothing but 0. The first answer takes a branch away, and the second one speaks about y.

x≤1 : Answers
x≤1 = ((first , 0) , no) ∷ []

x-is-1 y-is-x : Depth × Answer
x-is-1 = (first , 1) , yes
y-is-x = (second , 0) , yes

two-answers : (asked x≤1 second 0 ≡ just (y-is-x ∷ x-is-1 ∷ [])) × (without x≤1 2 second 0 ≡ (1 , 1 , 1) ∷ (1 , 1 , 0) ∷ [])
two-answers = refl , refl

-- CA36C had no outcome.
outcomes : (Landed.ask-without [] x≤1 second 0 2 2 9 ≡ nothing) × (ask-without [] x≤1 second 0 2 2 9 ≡ just (outcome ((1 , 1) ∷ []) exhausted))
         × (ask-without [] x≤1 second 0 2 1 9 ≡ just (outcome [] exhausted))
outcomes = refl , refl , refl

-- A cut: z is still drawn.
cut-off : (ask-without [] x≤1 second 0 2 3 0 ≡ just (outcome [] cut)) × (ask-without [] x≤1 second 0 2 3 9 ≡ just (outcome ((1 , 1) ∷ []) exhausted))
cut-off = refl , refl

-- "y is all of x, and y isn't 1" needs one answer, but about x.
other-draw : asked (y-is-x ∷ []) second 1 ≡ just (((first , 1) , no) ∷ [])
other-draw = refl

-- "y isn't 1" with x up to 2: rows are left in both branches, and two answers don't help either.
still-apart : (asked [] second 1 ≡ nothing) × (ask-without [] [] second 1 2 2 9 ≡ nothing)
still-apart = refl , refl

------------------------------------------------------------------------
-- 2. Opposite answers at one depth. The first one counts, in both orders.

opposite : (rows (((second , 0) , no) ∷ ((second , 0) , yes) ∷ x≤1) 2 ≡ rows (((second , 0) , no) ∷ x≤1) 2)
         × (rows (((second , 0) , yes) ∷ ((second , 0) , no) ∷ x≤1) 2 ≡ rows (((second , 0) , yes) ∷ x≤1) 2)
opposite = refl , refl

-- A depth that no draw reaches
unreachable : (tidy 2 (((second , 7) , yes) ∷ x-is-1 ∷ []) ≡ x-is-1 ∷ []) × (rows (((second , 7) , yes) ∷ x≤1) 2 ≡ rows x≤1 2)
unreachable = refl , refl
