{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37C: CA36C's 73 lists of old answers, with x at most 2 and v from 0 to 3, counted by what is
-- needed. No other module imports this one.
module CA37C.Count where

open import Kics.Base
open import CA35C.Asked
open import CA36C.Count using (lists)
open import CA37C.Decide

record Needs : Set where
  constructor needs
  field one-as-before one-elsewhere two-answers more-or-none : Nat

add-one : {l : Answers} {w : Which} {v : Nat} → Choice l 2 w v → Needs → Needs
add-one (by-one _ _)        (needs a b c d) = needs (suc a) b c d
add-one (by-rows (_ ∷ []) _) (needs a b c d) = needs a (suc b) c d
add-one (by-rows _ _)       (needs a b c d) = needs a b (suc c) d
add-one (neither _)         (needs a b c d) = needs a b c (suc d)

count : Which → List Answers → Needs
count w []       = needs 0 0 0 0
count w (l ∷ ls) = add-one (decide l 2 w 0) (add-one (decide l 2 w 1) (add-one (decide l 2 w 2) (add-one (decide l 2 w 3) (count w ls))))

-- The separate Python model in `ca37c/model.py` gives the same numbers.
of-x : count first lists ≡ needs 273 0 0 19
of-x = refl

of-y : count second lists ≡ needs 186 39 22 45
of-y = refl

of-z : count third lists ≡ needs 147 0 12 133
of-z = refl
