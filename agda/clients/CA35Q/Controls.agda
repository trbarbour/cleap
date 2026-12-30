{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35Q, what a user gets, computed by Agda. x is at most 2, unless a bound is given. A row
-- (x + y , z) pays the target x + 2y + 1 + 3z.
module CA35Q.Controls where

open import Kics.Base

open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA35Q.Caller

user : (r : Request) (b t c fuel : Nat) → Reply
user = ask 9 all-on []

-- An exclusion in one branch: the row of the other branch stays.
exclusion : (user (not-both 2 2 ∷ []) 2 7 0 9 ≡ complete []) × (user (not-both 2 2 ∷ []) 2 4 0 9 ≡ complete ((2 , 0) ∷ []))
exclusion = refl , refl

-- A relative statement: both rows go, as asked.
relative-one : (user (y-not-less 0 ∷ []) 2 7 0 9 ≡ complete []) × (user (y-not-less 0 ∷ []) 2 4 0 9 ≡ complete [])
relative-one = refl , refl

-- Target 7 has the rows (4 , 0) and (2 , 1). With little fuel the reply says that there may be more.
little-fuel : (user [] 2 7 1 9 ≡ complete ((4 , 0) ∷ (2 , 1) ∷ [])) × (user [] 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])) × (user (not-both 2 2 ∷ []) 2 7 1 3 ≡ incomplete [])
little-fuel = refl , refl , refl

-- Not supported: "y isn't 1" with x open, two exclusions that need two guards, and what nothing meets
not-supported : (user (y-differs 1 ∷ []) 2 4 0 9 ≡ unsupported) × (user (not-both 2 2 ∷ not-both 3 3 ∷ []) 3 4 0 9 ≡ unsupported)
              × (user (x-equals 1 ∷ x-equals 2 ∷ []) 2 4 0 9 ≡ unsupported)
not-supported = refl , refl , refl

-- The first one in words that are supported: x known, or branch by branch
instead : (user (x-equals 2 ∷ y-differs 1 ∷ []) 2 5 0 9 ≡ complete []) × (user (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 4 0 9 ≡ complete [])
        × (user (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ []))
instead = refl , refl , refl
