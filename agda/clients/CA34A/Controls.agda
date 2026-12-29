{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A, runs of `bundle` by computation. x is at most 2 and z at most 1. A row (x + y , z)
-- pays the target x + 2y + 1 + 3z.
module CA34A.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA19F.Package using (tree)
open import CA19F.Queries using (bundle-offer)
open import CA31A.Stock using (yes; no)
open import CA34A.Bundle
open import CA34A.Asked
open import CA34A.Shared using (when-x-is)

run : Supply → (b t c : Nat) → Decisions → Outcome (Nat × Nat)
run s b t c δ = search 9 δ (tree-at s b t c)

-- The answers by hand: 7 = 2 + 4 + 1 + 0 = 1 + 2 + 1 + 3, and 5 = 2 + 2 + 1 = 1 + 0 + 1 + 3.
all-open : (run [] 2 7 1 [] ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ []) exhausted) × (run [] 2 5 1 [] ≡ outcome ((3 , 0) ∷ (1 , 1) ∷ []) exhausted)
all-open = refl , refl

------------------------------------------------------------------------
-- 1. A value that is asked for under one bound and not under another. y = x - 1 is a question in
-- the branch x = 2. In the branch x = 1 it's y = 0, which comes without a question. "No" to it
-- loses y = 1 in the first, and in the second it has nothing to say: y = 0 stays.

asked-in-one : (when-x-is [] 2 1 ≡ key [] 2 1 (y-below-x 1)) × (when-x-is [] 1 0 ≡ nothing)
asked-in-one = refl , refl

not-one-less : run [] 2 5 1 (names-at [] 2 1 ((y-below-x 1 , no) ∷ [])) ≡ outcome ((1 , 1) ∷ []) exhausted
not-one-less = refl

-- "Yes" to it does nothing to x = 1 either, but takes 0 from the branch x = 2.
one-less : (run [] 2 3 1 [] ≡ outcome ((2 , 0) ∷ []) exhausted) × (run [] 2 3 1 (names-at [] 2 1 ((y-below-x 1 , yes) ∷ [])) ≡ outcome [] exhausted)
         × (run [] 2 5 1 (names-at [] 2 1 ((y-below-x 1 , yes) ∷ [])) ≡ outcome ((3 , 0) ∷ (1 , 1) ∷ []) exhausted)
one-less = refl , refl , refl

-- The first question is there in both branches, so its answer changes both.
not-equal : run [] 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome [] exhausted
not-equal = refl

------------------------------------------------------------------------
-- 2. The realised bound, not the initial one. The name of "is y 1?" in a draw up to the initial
-- bound 3 is that of the third question. In the branch x = 2 it's the second, and the third
-- question isn't there.

initial-bound : (when-x-is [] 3 1 ≡ key [] 3 1 (y-below-x 2)) × (when-x-is [] 2 1 ≡ key [] 3 1 (y-below-x 1))
              × (run [] 2 5 0 (names-at [] 3 0 ((y-below-x 2 , no) ∷ [])) ≡ outcome ((3 , 0) ∷ []) exhausted)
              × (run [] 2 5 0 (names-at [] 3 0 ((y-below-x 1 , no) ∷ [])) ≡ outcome [] exhausted)
initial-bound = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Contradictory answers: the first one counts.

first-counts : (run [] 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ (y-below-x 0 , yes) ∷ [])) ≡ outcome [] exhausted)
             × (run [] 2 7 1 (names-at [] 2 1 ((y-below-x 0 , yes) ∷ (y-below-x 0 , no) ∷ [])) ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ []) exhausted)
first-counts = refl , refl

------------------------------------------------------------------------
-- 4. The wrong supply. Names for [] do nothing at `left []`. At `right []` they do harm: there
-- the name of y's first question belongs to x's first question. So "y isn't x" is read as "x
-- isn't 2", and (2 , 1), where y IS x, comes back.

wrong-supply : (run (left []) 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ []) exhausted)
             × (key [] 2 1 (y-below-x 0) ≡ key (right []) 2 1 (x-is 2))
             × (run (right []) 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome ((2 , 1) ∷ []) exhausted)
wrong-supply = refl , refl , refl

right-supply : (run (left []) 2 7 1 (names-at (left []) 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome [] exhausted)
             × (run (right []) 2 7 1 (names-at (right []) 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome [] exhausted)
right-supply = refl , refl

------------------------------------------------------------------------
-- 5. The status and the order. With x known to be 2 and y equal to it only z is open, and one
-- unit of fuel is enough. Without the answers it isn't.

less-fuel : (search 1 (names-at [] 2 1 ((x-is 2 , yes) ∷ (y-below-x 0 , yes) ∷ [])) (tree-at [] 2 7 1) ≡ outcome ((4 , 0) ∷ []) exhausted)
          × (search 1 [] (tree-at [] 2 7 1) ≡ outcome [] cut)
less-fuel = refl , refl

-- An answer in one branch: say what x is as well. That takes the other branches away.
in-one-branch : run [] 2 5 1 (names-at [] 2 1 ((x-is 2 , yes) ∷ (y-below-x 1 , yes) ∷ [])) ≡ outcome ((3 , 0) ∷ []) exhausted
in-one-branch = refl
