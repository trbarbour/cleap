{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37A, closed cases, each computed by Agda. `user` is this step's caller. No other module imports this one.
module CA37A.Controls where

open import Kics.Base
open import CA28O.Way using (all-on)
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is; y-below-x)
open import CA35B.Language
open import CA35Q.Caller using (Reply; complete; incomplete; unsupported)
open import CA36A.Select using (without)
open import CA36B.Guard using (when-known)
open import CA37A.Caller using (ask)
open import CA37A.Select
open import CA37A.Table

user : (r : Request) (b t c fuel : Nat) → Reply
user = ask when-known 9 all-on []

------------------------------------------------------------------------
-- 1. The table. Each row begins with y = x.

rows : (table (meant (not-both 1 1 ∷ [])) 2 ≡ (true ∷ []) ∷ (false ∷ true ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ [])
     × (mark 1 1 (table (meant (not-both 1 1 ∷ [])) 2) ≡ table (meant []) 2)
rows = refl , refl

-- A pair that isn't there changes nothing.
outside : (mark 3 0 (table (meant []) 2) ≡ table (meant []) 2) × (mark 1 2 (table (meant []) 2) ≡ table (meant []) 2)
outside = refl , refl

------------------------------------------------------------------------
-- 2. Names first, then the first exclusion, then the others

names-first : quick (x-differs 1 ∷ []) 2 ≡ names ((x-is 1 , no) ∷ [])
names-first = refl

order : (quick (not-both 1 1 ∷ not-both 2 1 ∷ []) 2 ≡ guard 1 1 ((y-below-x 1 , no) ∷ [])) × (quick (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 ≡ guard 1 1 ((y-below-x 1 , no) ∷ []))
order = refl , refl

-- Two copies. Without one copy the pair still isn't wanted, so CA35B's candidate needs no second look.
copies : (candidate (not-both 1 1 ∷ not-both 1 1 ∷ []) 2 (table (meant (not-both 1 1 ∷ not-both 1 1 ∷ [])) 2) 1 1 (meant (not-both 1 1 ∷ []) 1 1) ≡ nothing)
       × (quick (not-both 1 1 ∷ not-both 1 1 ∷ []) 2 ≡ guard 1 1 [])
copies = refl , refl

-- Two exclusions in different branches, and a contradiction
refused : (quick (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 ≡ no-route) × (quick (x-equals 1 ∷ x-equals 2 ∷ []) 2 ≡ no-route)
        × (quick (x-equals 1 ∷ x-equals 2 ∷ not-both 1 1 ∷ []) 2 ≡ no-route)
refused = refl , refl , refl

-- x is 2 and y is 2, but not both: the guard makes the contradiction.
guarded-away : quick (x-equals 2 ∷ y-equals 2 ∷ not-both 1 0 ∷ not-both 2 2 ∷ []) 2 ≡ guard 2 2 ((x-is 1 , no) ∷ (x-is 2 , yes) ∷ (y-below-x 1 , no) ∷ (y-below-x 0 , yes) ∷ [])
guarded-away = refl

------------------------------------------------------------------------
-- 3. Replies, also with little fuel

replies : (user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])) × (user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ []))
        × (user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 4 0 9 ≡ complete []) × (user (not-both 1 0 ∷ not-both 2 2 ∷ []) 2 7 0 9 ≡ unsupported)
replies = refl , refl , refl , refl
