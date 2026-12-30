{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C, closed cases, each computed by Agda. x is at most 2, y at most x and z at most y. A row
-- (x , y) pays the target x + y + z.
module CA36C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA35C.Asked
open import CA35C.Bounds
open import CA36C.Presets
open import CA36C.Client
open import CA36C.Verdict

asked : Answers → Which → Nat → Kind
asked l w v = kind (verdict l 2 w v)

rows : Answers → Which → (v t : Nat) → Maybe (Outcome (Nat × Nat))
rows l w v t = ask-without [] l w v 2 t 9

------------------------------------------------------------------------
-- 1. "y isn't 1" with x at most 1. The depth is 0 where x is 1. Where x is 0, y has no question.

x≤1 : Answers
x≤1 = ((first , 0) , no) ∷ []

y-isn't-1 : (asked x≤1 second 1 ≡ answer 0 no) × (rows x≤1 second 1 2 ≡ just (outcome [] exhausted)) × (rows x≤1 second 1 1 ≡ just (outcome ((1 , 0) ∷ []) exhausted))
y-isn't-1 = refl , refl , refl

-- CA35C refuses it, since the bound of y isn't settled there, whatever bound the question has in mind.
not-before : (answered [] (in-range first 2 2 no ∷ in-range second 1 1 no ∷ []) 2 2 9 ≡ nothing) × (answered [] (in-range first 2 2 no ∷ in-range second 2 1 no ∷ []) 2 2 9 ≡ nothing)
not-before = refl , refl

-- With x up to 2 the branches x = 2 and x = 1 want the depths 1 and 0.
x-free : (asked [] second 1 ≡ differ) × (rows [] second 1 2 ≡ nothing)
x-free = refl , refl

------------------------------------------------------------------------
-- 2. "z isn't 1", where y varies

-- y at most 1
y≤1 : asked x≤1 third 1 ≡ answer 0 no
y≤1 = refl

-- x is 2 and y is 2 or 0: the depth is 1, and the draw up to 0 ends before it.
y-2-or-0 : Answers
y-2-or-0 = ((first , 0) , yes) ∷ ((second , 1) , no) ∷ []

ends-before : (asked y-2-or-0 third 1 ≡ answer 1 no) × (rows y-2-or-0 third 1 5 ≡ just (outcome [] exhausted)) × (rows y-2-or-0 third 1 4 ≡ just (outcome ((2 , 2) ∷ []) exhausted))
           × (rows y-2-or-0 third 1 2 ≡ just (outcome ((2 , 0) ∷ []) exhausted))
ends-before = refl , refl , refl , refl

-- x is 2 and y isn't 0: the depths are 1 and 0.
y-2-or-1 : asked (((first , 0) , yes) ∷ ((second , 1) , yes) ∷ []) third 1 ≡ differ
y-2-or-1 = refl

------------------------------------------------------------------------
-- 3. A branch without v can be in the way. Only x = 2 offers y = 2. But a "no" at the depth 0 also takes
-- y = 1 from the branch x = 1, which never had a 2.

in-the-way : asked [] second 2 ≡ differ
in-the-way = refl

-- Without that branch it goes.
out-of-the-way : asked (((first , 1) , no) ∷ []) second 2 ≡ answer 0 no
out-of-the-way = refl

------------------------------------------------------------------------
-- 4. No branch has v, and a branch has nothing but v

no-3 : (asked [] second 3 ≡ none-needed) × (rows [] second 3 2 ≡ just (outcome ((2 , 0) ∷ (1 , 1) ∷ []) exhausted))
no-3 = refl , refl

-- "y is all of x": y is 1 in the branch x = 1 only, and "y isn't 1" would leave nothing there.
y-is-x : Answers
y-is-x = ((second , 0) , yes) ∷ []

empty-branch : (asked y-is-x second 1 ≡ one-is-empty) × (rows y-is-x second 1 2 ≡ nothing) × (asked y-is-x second 3 ≡ none-needed)
empty-branch = refl , refl , refl

------------------------------------------------------------------------
-- 5. Nobody asks "is y 0?". "y isn't 0" is a "yes" to the last question, if there is one.

y-isn't-0 : (asked (((first , 0) , yes) ∷ []) second 0 ≡ answer 1 yes) × (asked x≤1 second 0 ≡ one-is-empty) × (asked (((first , 0) , no) ∷ ((first , 1) , yes) ∷ []) second 0 ≡ answer 0 yes)
y-isn't-0 = refl , refl , refl

-- Here y is 1 and nothing else. The answer "no" to "is it 1?" goes in front of the old "yes" and would
-- bring in y = 0, which was not offered. So it isn't taken for "y isn't 1".
settled : asked (((first , 0) , yes) ∷ ((second , 0) , no) ∷ ((second , 1) , yes) ∷ []) second 1 ≡ one-is-empty
settled = refl

------------------------------------------------------------------------
-- 6. With little fuel the outcome is that of the loops too.

little-fuel : (ask-without [] x≤1 second 1 2 1 1 ≡ just (excluded x≤1 second 1 2 1 1)) × (ask-without [] x≤1 second 1 2 1 3 ≡ just (excluded x≤1 second 1 2 1 3))
little-fuel = refl , refl
