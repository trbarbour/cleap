{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36C: all requests of a small size, counted by kind. x is at most 2. There are up to two answers
-- about x and y at the depths 0 and 1, and the value v goes from 0 to 3. No other module imports this one.
module CA36C.Count where

open import Agda.Builtin.Nat using (_+_)
open import Kics.Base
open import CA31A.Stock using (Answer; yes; no)
open import CA35C.Asked
open import CA36C.Verdict

singles : List ((Which × Nat) × Answer)
singles = ((first , 0) , yes) ∷ ((first , 0) , no) ∷ ((first , 1) , yes) ∷ ((first , 1) , no)
        ∷ ((second , 0) , yes) ∷ ((second , 0) , no) ∷ ((second , 1) , yes) ∷ ((second , 1) , no) ∷ []

each : {A B : Set} → (A → List B) → List A → List B
each f []       = []
each f (x ∷ xs) = f x ++ each f xs

lists : List Answers
lists = [] ∷ (each (λ a → (a ∷ []) ∷ []) singles ++ each (λ a → each (λ c → (a ∷ c ∷ []) ∷ []) singles) singles)

record Counts : Set where
  constructor counted
  field nothing-to-say empties-one one-answer no-answer : Nat

add-kind : Kind → Counts → Counts
add-kind none-needed  (counted n e s a) = counted (suc n) e s a
add-kind one-is-empty (counted n e s a) = counted n (suc e) s a
add-kind (answer _ _) (counted n e s a) = counted n e (suc s) a
add-kind differ       (counted n e s a) = counted n e s (suc a)

count : Which → List Answers → Counts
count w []       = counted 0 0 0 0
count w (l ∷ ls) = add-kind (sort-of 0) (add-kind (sort-of 1) (add-kind (sort-of 2) (add-kind (sort-of 3) (count w ls))))
  where
  sort-of : Nat → Kind
  sort-of v = kind (verdict l 2 w v)

-- 73 lists times four values each. The separate Python model in the report gives the same numbers.
of-x : count first lists ≡ counted 144 19 129 0
of-x = refl

of-y : count second lists ≡ counted 121 73 65 33
of-y = refl

of-z : count third lists ≡ counted 107 67 40 78
of-z = refl
