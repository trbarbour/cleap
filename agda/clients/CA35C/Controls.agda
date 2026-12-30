{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C, closed cases, each computed by Agda. x is at most 2, y at most x and z at most y. A row
-- (x , y) pays the target x + y + z.
module CA35C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA35C.Chain
open import CA35C.Asked
open import CA35C.Bounds

ends : Answers → (t : Nat) → Outcome (Nat × Nat)
ends l t = search 9 (names [] 2 t l) (tree-at [] 2 t)

------------------------------------------------------------------------
-- 1. The rows without answers

before : (ends [] 2 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ []) exhausted) × (ends [] 3 ≡ outcome ((2 , 1) ∷ (1 , 1) ∷ []) exhausted)
       × (ends [] 4 ≡ outcome ((2 , 2) ∷ (2 , 1) ∷ []) exhausted) × (ends [] 6 ≡ outcome ((2 , 2) ∷ []) exhausted)
before = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. Branches that share a depth. "z isn't y" takes z = 1 where y is 1, and z = 2 where y is 2.

z-isn't-y : Answers
z-isn't-y = ((third , 0) , no) ∷ []

shared : (ends z-isn't-y 3 ≡ outcome ((2 , 1) ∷ []) exhausted) × (ends z-isn't-y 6 ≡ outcome [] exhausted)
shared = refl , refl

-- Target 4 is 2 + 1 + 1, which goes, and 2 + 2 + 0, which stays.
beside : ends z-isn't-y 4 ≡ outcome ((2 , 2) ∷ []) exhausted
beside = refl

------------------------------------------------------------------------
-- 3. The bound 0 in the middle. Where y is 0, z has no question, and no answer about z does anything.

no-question : (l : Answers) → left-by l third 0 ≡ left-by [] third 0
no-question l = refl

-- (2 , 0) has z = 0 = y, and is still there after "z isn't y".
zero-stays : ends z-isn't-y 2 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ []) exhausted
zero-stays = refl

------------------------------------------------------------------------
-- 4. Values. The bound of z has to be settled, and has to be the one that is meant.

x-is-2 y-isn't-2 y-is-1 : Asked
x-is-2 = in-range first 2 2 yes
y-isn't-2 = in-range second 2 2 no
y-is-1 = in-range second 2 1 yes

-- "z isn't 1", with 1 or 2 as the bound that the question has in mind
z-isn't-1 : Nat → Request
z-isn't-1 m = x-is-2 ∷ y-isn't-2 ∷ y-is-1 ∷ in-range third m 1 no ∷ []

right-bound : (answered [] (z-isn't-1 1) 2 4 9 ≡ just (outcome [] exhausted)) × (answered [] (z-isn't-1 1) 2 3 9 ≡ just (outcome ((2 , 1) ∷ []) exhausted))
right-bound = refl , refl

wrong-bound : answered [] (z-isn't-1 2) 2 4 9 ≡ nothing
wrong-bound = refl

-- What the refused question would have done: its depth is that of 1 in a draw up to 2. In the branch
-- y = 1 nobody asks at that depth, and the row 2 + 1 + 1 would stay.
if-taken : (ends (by-depth (z-isn't-1 2)) 4 ≡ outcome ((2 , 1) ∷ []) exhausted) × (as-meant (z-isn't-1 2) 2 4 9 ≡ outcome [] exhausted)
if-taken = refl , refl

-- "y is 1" alone leaves y = 2 open, since the search asks about 2 first. So z's bound isn't settled.
still-open : (answered [] (x-is-2 ∷ y-is-1 ∷ in-range third 1 1 no ∷ []) 2 4 9 ≡ nothing) × (answered [] (in-range third 1 1 no ∷ []) 2 4 9 ≡ nothing)
still-open = refl , refl

-- With y settled to be 0, z can't be asked about at all.
below-zero : (answered [] (x-is-2 ∷ y-isn't-2 ∷ in-range second 2 1 no ∷ []) 2 2 9 ≡ just (outcome ((2 , 0) ∷ []) exhausted))
           × (answered [] (x-is-2 ∷ y-isn't-2 ∷ in-range second 2 1 no ∷ in-range third 0 1 no ∷ []) 2 2 9 ≡ nothing)
below-zero = refl , refl

------------------------------------------------------------------------
-- 5. Fuel. With x and y settled only z's one question is left.

fuel : (answered [] (x-is-2 ∷ y-isn't-2 ∷ y-is-1 ∷ []) 2 4 0 ≡ just (outcome [] cut)) × (answered [] (x-is-2 ∷ y-isn't-2 ∷ y-is-1 ∷ []) 2 4 1 ≡ just (outcome ((2 , 1) ∷ []) exhausted))
fuel = refl , refl
