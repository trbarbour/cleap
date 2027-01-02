{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38C: CA36C's 73 lists of old answers again, with x at most 2 and v from 0 to 3, for the draw z. CA37C left 133 of these requests open. Now each
-- has three answers, or a proof that no list says it. No other module imports this one.
module CA38C.Count where

open import Kics.Base
open import CA35C.Asked
open import CA36C.Count using (lists)
open import CA38C.Decide

record Needs : Set where
  constructor needs
  field two-at-most three no-list : Nat

add-one : {l : Answers} {w : Which} {v : Nat} → Any l 2 w v → Needs → Needs
add-one (by-two _ _)   (needs a b c) = needs (suc a) b c
add-one (by-three _ _) (needs a b c) = needs a (suc b) c
add-one (by-none _)    (needs a b c) = needs a b (suc c)

count : Which → List Answers → Needs
count w []       = needs 0 0 0
count w (l ∷ ls) = add-one (decide-any l 2 w 0) (add-one (decide-any l 2 w 1) (add-one (decide-any l 2 w 2) (add-one (decide-any l 2 w 3) (count w ls))))

-- CA37C's model in Python had the 16.
of-z : count third lists ≡ needs 159 16 117
of-z = refl
