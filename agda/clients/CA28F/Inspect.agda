{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28F, the part that runs. CA25D counts the winners of each block that a bounded search
-- reaches, and gives a split that is stopped the bounds 0 and all rows. Here a caller may pay to
-- look into stopped splits. One unit opens one of them: its rows are parted by the split's bit,
-- and each part is a block, which is counted at once, or stopped at the next split. The units are
-- for the two numbers only. The search has its own fuel and learns nothing. There is no proof here.
module CA28F.Inspect where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (Decisions ; ID ; decided ; status)
open import CA14C.Program using (Keys)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20D.Account using (account ; told-by)
open import CA23F.Interval using (Bounds ; _to_ ; _⊕_ ; exactly ; Report ; report ; all-rows)
open import CA25D.Direct using (winners)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. What is known of a plan

data Piece (A : Set) : Set where
  counted : Nat → Piece A                                          -- a block, and how many rows win it
  closed  : Nat → Decisions → ID → Plan A → Plan A → Piece A       -- a stopped split, and how many rows reach it

bounds-in : Piece A → Bounds
bounds-in (counted k)        = exactly k
bounds-in (closed w _ _ _ _) = 0 to w

total : List (Piece A) → Bounds
total []       = 0 to 0
total (x ∷ xs) = bounds-in x ⊕ total xs

-- The rows that reach each closed piece, in the order of the plan. This is all that a caller's
-- order of opening may depend on.
widths : List (Piece A) → List Nat
widths []                      = []
widths (counted _ ∷ xs)        = widths xs
widths (closed w _ _ _ _ ∷ xs) = w ∷ widths xs

------------------------------------------------------------------------
-- 2. Which piece is opened next: the place of one of these numbers

Order : Set
Order = List Nat → Nat

-- A place that isn't there stands for the first one, so no unit is lost.
is-there : Nat → List Nat → Bool
is-there _       []       = false
is-there zero    (_ ∷ _)  = true
is-there (suc j) (_ ∷ ws) = is-there j ws

or-first : Bool → Nat → Nat
or-first true  j = j
or-first false j = 0

there : Nat → List Nat → Nat
there j ws = or-first (is-there j ws) j

leftmost : Order
leftmost _ = 0

-- The first one that no other exceeds. The numbers are compared as machine numbers (`_<_` of Agda.Builtin.Nat):
-- they grow as 2 to the number of open keys, so a comparison that counts down would not end.
widest : Order
widest []       = 0
widest (w ∷ ws) = go w 0 1 ws
  where
  go  : (most at next : Nat) → List Nat → Nat
  goC : Bool → (most at next v : Nat) → List Nat → Nat
  go most at next []       = at
  go most at next (v ∷ vs) = goC (most < v) most at next v vs
  goC true  most at next v vs = go v next (suc next) vs
  goC false most at next v vs = go most at (suc next) vs

------------------------------------------------------------------------
-- 3. Opening. The two parts take the place of the split.

module _ (m : Nat) (ws : Keys m) where

  pieces  : Nat → Decisions → Plan A → List (Piece A)
  piecesC : Maybe Bool → Nat → Decisions → ID → Plan A → Plan A → List (Piece A)
  pieces f δ (block n ks gs _) = counted (winners m ws n δ ks gs) ∷ []
  pieces f δ (split i p q)     = piecesC (decided i δ) f δ i p q
  piecesC (just false) f       δ i p q = pieces f δ p
  piecesC (just true)  f       δ i p q = pieces f δ q
  piecesC nothing      zero    δ i p q = closed (all-rows m ws δ) δ i p q ∷ []
  piecesC nothing      (suc f) δ i p q = pieces f ((i , false) ∷ δ) p ++ pieces f ((i , true) ∷ δ) q

  -- A split on a decided key costs nothing, so each part ends at a block or at an open key.
  opened : Decisions → ID → Plan A → Plan A → List (Piece A)
  opened δ i p q = pieces 0 ((i , false) ∷ δ) p ++ pieces 0 ((i , true) ∷ δ) q

  open-at : Nat → List (Piece A) → List (Piece A)
  open-at j       []                      = []
  open-at j       (counted k ∷ xs)        = counted k ∷ open-at j xs
  open-at zero    (closed _ δ i p q ∷ xs) = opened δ i p q ++ xs
  open-at (suc j) (closed w δ i p q ∷ xs) = closed w δ i p q ∷ open-at j xs

  -- The pieces after at most k units, and the units that found nothing closed
  looked  : Order → Nat → List (Piece A) → List (Piece A) × Nat
  lookedC : Order → Nat → List Nat → List (Piece A) → List (Piece A) × Nat
  looked o zero    xs = xs , 0
  looked o (suc k) xs = lookedC o k (widths xs) xs
  lookedC o k []       xs = xs , suc k
  lookedC o k (v ∷ vs) xs = looked o k (open-at (there (o (v ∷ vs)) (v ∷ vs)) xs)

------------------------------------------------------------------------
-- 4. What a caller sees: f units for the search, k for looking

  inspected : Order → Nat → Nat → Decisions → Plan A → List (Piece A)
  inspected o k f δ p = fst (looked o k (pieces f δ p))

  interval : Order → Nat → Nat → Decisions → Plan A → Bounds
  interval o k f δ p = total (inspected o k f δ p)

  -- The status is the bounded search's. No unit for looking is in it.
  reported : Order → Nat → Nat → Decisions → Plan A → Report
  reported o k f δ p = report (interval o k f δ p) (status (told-by (account f δ [] p)))

------------------------------------------------------------------------
-- 5. The work

-- Starts of the solver: one for each block that is counted
solves : List (Piece A) → Nat
solves []                      = 0
solves (counted _ ∷ xs)        = suc (solves xs)
solves (closed _ _ _ _ _ ∷ xs) = solves xs

-- The units that open every split that some row reaches
to-open  : Decisions → Plan A → Nat
to-openC : Maybe Bool → Decisions → ID → Plan A → Plan A → Nat
to-open δ (block _ _ _ _) = 0
to-open δ (split i p q)   = to-openC (decided i δ) δ i p q
to-openC (just false) δ i p q = to-open δ p
to-openC (just true)  δ i p q = to-open δ q
to-openC nothing      δ i p q = suc (to-open ((i , false) ∷ δ) p + to-open ((i , true) ∷ δ) q)

still-to-open : List (Piece A) → Nat
still-to-open []                      = 0
still-to-open (counted _ ∷ xs)        = still-to-open xs
still-to-open (closed _ δ i p q ∷ xs) = to-openC nothing δ i p q + still-to-open xs
