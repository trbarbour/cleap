{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B, closed cases, each computed by Agda. x is at most 2, unless a bound is given. A row
-- (x + y , z) pays the target x + 2y + 1 + 3z.
module CA35B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (exact; run)
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is; y-below-x; z-is; names-at) renaming (Said to Answers)
open import CA34A.Bundle using (tree-at)
open import CA35B.Guarded using (except-at)
open import CA35B.Language
open import CA35B.Run

-- What the interpreter chose
data Way : Set where
  names  : Answers → Way
  guard  : (u v : Nat) → Answers → Way      -- with names for the other statements
  refuse : Way

way : (r : Request) (b : Nat) → Way
way r b = by (plan r b)
  where
  by : Plan r b → Way
  by (by-names n)           = names (list n)
  by (by-guard u v _ n _ _) = guard u v (list n)
  by (no-way _)            = refuse

------------------------------------------------------------------------
-- 1. The three kinds of statement

-- Relative: "y isn't x" is one name, in all branches.
relative-way : (way (y-not-less 0 ∷ []) 2 ≡ names ((y-below-x 0 , no) ∷ [])) × (way (y-less 1 ∷ []) 2 ≡ names ((y-below-x 1 , yes) ∷ (y-below-x 0 , no) ∷ []))
relative-way = refl , refl

-- Absolute: "y isn't 1" has a name if x is known, or at most 1. Up to 2 it has none, and is refused.
absolute-way : (way (x-equals 2 ∷ y-differs 1 ∷ []) 2 ≡ names ((x-is 1 , no) ∷ (x-is 2 , yes) ∷ (y-below-x 1 , no) ∷ []))
             × (way (y-differs 1 ∷ []) 1 ≡ names ((y-below-x 0 , no) ∷ [])) × (way (y-differs 1 ∷ []) 2 ≡ refuse)
absolute-way = refl , refl , refl

-- In one branch: "y isn't 1 where x is 1" has a name up to 1, and needs the guard up to 2.
one-branch-way : (way (not-both 1 1 ∷ []) 1 ≡ names ((y-below-x 0 , no) ∷ [])) × (way (not-both 1 1 ∷ []) 2 ≡ guard 1 1 [])
one-branch-way = refl , refl

-- Together. The same exclusion in all branches is relative again, and the guard is needed no more.
-- "y isn't 1" said branch by branch is one guard and one name.
together : (way (not-both 1 1 ∷ not-both 2 2 ∷ []) 2 ≡ names ((y-below-x 0 , no) ∷ []))
         × (way (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 ≡ guard 1 1 ((y-below-x 1 , no) ∷ []))
together = refl , refl

-- Names can't say "nothing at all", since every draw gives something. So this is refused.
nothing-fits : way (x-equals 1 ∷ x-equals 2 ∷ []) 2 ≡ refuse
nothing-fits = refl

------------------------------------------------------------------------
-- 2. A name in place of the guard

-- "y isn't 1 where x is 1" means only y = x - 0 in that branch. Its name, used in the whole search, takes
-- the row x = y = 2 with it.
renamed : (t c fuel : Nat) → Outcome (Nat × Nat)
renamed t c fuel = search fuel (names-at [] 2 c ((y-below-x 0 , no) ∷ [])) (tree-at [] 2 t c)

in-the-branch : (renamed 4 0 9 ≡ outcome [] exhausted) × (interpret [] (not-both 1 1 ∷ []) 2 4 0 9 ≡ just (outcome [] exhausted))
in-the-branch = refl , refl

in-the-other : (renamed 7 0 9 ≡ outcome [] exhausted) × (interpret [] (not-both 1 1 ∷ []) 2 7 0 9 ≡ just (outcome ((4 , 0) ∷ []) exhausted))
in-the-other = refl , refl

------------------------------------------------------------------------
-- 3. Little fuel

-- 7 is paid by (4 , 0), and by x = y = z = 1. The second one comes later in the search.
some-rows : (interpret [] [] 2 7 1 9 ≡ just (outcome ((4 , 0) ∷ (2 , 1) ∷ []) exhausted)) × (interpret [] [] 2 7 1 3 ≡ just (outcome ((4 , 0) ∷ []) cut))
          × (interpret [] (not-both 2 2 ∷ []) 2 7 1 9 ≡ just (outcome ((2 , 1) ∷ []) exhausted)) × (interpret [] (not-both 2 2 ∷ []) 2 7 1 3 ≡ just (outcome [] cut))
some-rows = refl , refl , refl , refl

-- Where both ways are right, at the bound 1, the name saves a question and the guard doesn't. So
-- the same rows can come with another status.
less-asked : (search 1 (names-at [] 1 0 ((y-below-x 0 , no) ∷ [])) (tree-at [] 1 9 0) ≡ outcome [] exhausted) × (search 1 [] (except-at [] 1 9 0 1 1) ≡ outcome [] cut)
less-asked = refl , refl
