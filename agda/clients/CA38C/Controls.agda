{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C, closed cases, each computed by Agda. x is at most b, y at most x and z at most y. No other module imports this one.
module CA38C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA35C.Asked
open import CA37C.Rows
import CA37C.Decide as Two
open import CA38C.Decide
open import CA38C.Needed

asked : (l : Answers) (b : Nat) (w : Which) (v : Nat) → Maybe Answers
asked l b w v = answers-of (decide-any l b w v)

------------------------------------------------------------------------
-- 1. The smallest case that needs three: x is at most 1, and z isn't 0. Only the row (1 , 1 , 1) is left. Every draw offers 0 in some branch, and each
-- needs its own answer: "x is 1", "y is x" and "z is y".

largest : Which → Depth
largest w = w , 0

three-answers : Answers
three-answers = (largest first , yes) ∷ (largest second , yes) ∷ (largest third , yes) ∷ []

-- Without the one to x, to y or to z, there are more rows.
all-needed : (without [] 1 third 0 ≡ (1 , 1 , 1) ∷ []) × (Two.new-answers (Two.decide [] 1 third 0) ≡ nothing) × (asked [] 1 third 0 ≡ just three-answers)
           × (rows ((largest second , yes) ∷ (largest third , yes) ∷ []) 1 ≡ (1 , 1 , 1) ∷ (0 , 0 , 0) ∷ [])
           × (rows ((largest first , yes) ∷ (largest third , yes) ∷ []) 1 ≡ (1 , 1 , 1) ∷ (1 , 0 , 0) ∷ [])
           × (rows ((largest first , yes) ∷ (largest second , yes) ∷ []) 1 ≡ (1 , 1 , 1) ∷ (1 , 1 , 0) ∷ [])
all-needed = refl , refl , refl , refl , refl , refl

replies : (Two.ask-without [] [] third 0 1 3 9 ≡ nothing) × (ask-without [] [] third 0 1 3 9 ≡ just (outcome ((1 , 1) ∷ []) exhausted))
        × (ask-without [] [] third 0 1 2 9 ≡ just (outcome [] exhausted))
replies = refl , refl , refl

-- Earlier exclusions: with x up to 2 and "z isn't y" the same request again needs three. "y isn't 0" keeps CA37C's two.
after-others : (asked (((third , 0) , no) ∷ []) 2 third 0 ≡ just (((first , 0) , yes) ∷ ((second , 0) , yes) ∷ ((third , 1) , yes) ∷ []))
             × (asked (((first , 0) , no) ∷ []) 2 second 0 ≡ Two.new-answers (Two.decide (((first , 0) , no) ∷ []) 2 second 0))
after-others = refl , refl

------------------------------------------------------------------------
-- 2. A longer list with repeated and contradicting answers, and answers that nobody asks for. It says the request, and so three answers do.

long : Answers
long = (largest third , yes) ∷ (largest third , no) ∷ (largest first , yes) ∷ (largest second , yes) ∷ (largest second , yes) ∷ ((third , 5) , no) ∷ []

shortened : let x , y , z , _ = one-each-is-enough [] 1 third 0 long refl in one-each x y z ≡ three-answers
shortened = refl

------------------------------------------------------------------------
-- 3. "y isn't 1" with x up to 2: no list says it. y would need two answers, and the branches x = 1 and x = 2 would each lose another number.

never : Not-by-any [] 2 second 1
never = by (decide-any [] 2 second 1) refl
  where
  by : (c : Any [] 2 second 1) → answers-of c ≡ nothing → Not-by-any [] 2 second 1
  by (by-two c n)   e = λ _ _ → n e
  by (by-three _ _) ()
  by (by-none n)    _ = n

-- "y and z aren't the last number but one", x up to 2. Three answers leave (2 , 2 , 2) and (1 , 1 , 1), with one open question. Without fuel the search is cut.
last-but-one : Answers
last-but-one = ((second , 1) , no) ∷ ((third , 1) , no) ∷ []

cut-off : (without last-but-one 2 third 0 ≡ (2 , 2 , 2) ∷ (1 , 1 , 1) ∷ []) × (Two.ask-without [] last-but-one third 0 2 3 9 ≡ nothing)
        × (ask-without [] last-but-one third 0 2 3 0 ≡ just (outcome [] cut)) × (ask-without [] last-but-one third 0 2 3 1 ≡ just (outcome ((1 , 1) ∷ []) exhausted))
cut-off = refl , refl , refl , refl
