{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M, closed cases with results written by hand, and refuted stronger claims.
module CA25M.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; outcome; answers; status; cut; exhausted)
open import CA11H.Workload using (tied) renaming (result to change)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (request)
open import CA23M.Client using (reply)
open import CA25M.Updates
open import CA25M.Right

-- 4 with four ones and two coins, from fuel 2, one unit at a time: one answer; none, and more
-- to come; two of the same price at once; and only the end of the search.
unit-by-unit : follow 0 4 4 2 0 2 (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) ≡ reply ((4 , 0) ∷ []) cut ∷ reply [] cut ∷ reply ((2 , 1) ∷ (0 , 2) ∷ []) cut ∷ reply [] exhausted ∷ []
unit-by-unit = refl

-- The search itself, anew for each fuel
from-search : again (change tied 4 4 2) 0 2 (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) ≡ follow 0 4 4 2 0 2 (1 ∷ 1 ∷ 1 ∷ 1 ∷ [])
from-search = refl

-- In one step, in two, with nothing granted, and after the end
other-grants : (follow 0 4 4 2 0 2 (4 ∷ []) ≡ reply ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted ∷ [])
             × ((follow 0 4 4 2 1 3 (0 ∷ 3 ∷ 5 ∷ []) ≡ reply [] cut ∷ reply ((2 , 1) ∷ (0 , 2) ∷ []) exhausted ∷ reply [] exhausted ∷ []))
other-grants = refl , refl

-- No solution: only the status can change. One that costs nothing but the looking.
edges : (follow 0 3 0 2 0 1 (1 ∷ []) ≡ reply [] exhausted ∷ []) × (follow 0 0 1 1 0 1 (1 ∷ []) ≡ reply ((0 , 0) ∷ []) exhausted ∷ [])
edges = refl , refl

-- A second coin worth 3
three : follow 1 6 6 2 1 5 (1 ∷ 1 ∷ 1 ∷ []) ≡ reply ((3 , 1) ∷ []) cut ∷ reply ((0 , 2) ∷ []) cut ∷ reply [] exhausted ∷ []
three = refl

-- A late update makes its own rows and no others.
late : follow 0 1000000 1000000 500000 399998 899999 (3 ∷ []) ≡ reply ((200004 , 399998) ∷ (200002 , 399999) ∷ (200000 , 400000) ∷ []) cut ∷ []
late = refl

------------------------------------------------------------------------
-- 1. "No new answer, so there is nothing more." After fuel 4 two more come.

empty-is-end : ((t b c f : Nat) → news 0 t b c f (suc f) ≡ [] → (g : Nat) → news 0 t b c f (suc f + g) ≡ []) → ⊥
empty-is-end h = none (h 4 4 2 3 refl 1)
  where
  none : (2 , 1) ∷ (0 , 2) ∷ [] ≡ [] → ⊥
  none ()

-- 2. "A new status comes with a new answer."

status-needs-news : ((t b c f : Nat) → news 0 t b c f (suc f) ≡ [] → status (change tied t b c f) ≡ status (change tied t b c (suc f))) → ⊥
status-needs-news h = differ (h 4 4 2 5 refl)
  where
  differ : cut ≡ exhausted → ⊥
  differ ()

same-status : (news 0 4 4 2 3 4 ≡ []) × (status (change tied 4 4 2 3) ≡ status (change tied 4 4 2 4))
same-status = refl , refl

-- 3. The number received is enough for a coin worth 2 or more only. With 1 and 1 the search
-- finds the middle one last: dropping two of the three gives one twice and one never.

worth-one : (answers (request 0 2 2 2 3) ≡ (2 , 0) ∷ (0 , 2) ∷ []) × (skip 2 (answers (request 0 2 2 2 4)) ≡ (0 , 2) ∷ [])
worth-one = refl , refl
