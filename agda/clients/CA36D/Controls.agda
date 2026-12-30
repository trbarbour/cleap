{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D, closed cases with numbers written by hand. Four blocks on five bits lie on two sides that share nothing, but no
-- single bit says so, only solves do. While one pair between the sides is unknown, all are one region. The next solve makes two. Then what a region gets of
-- the ledger. Each region is written as the places of its members, the oldest member as 0.
module CA36D.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; Ledger ; cell ; look ; thirds ; fresh ; triple-solved)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA36D.Client
open import CA36D.Regions

private variable
  j n : Nat

private
  place-of : Var n → Nat
  place-of {suc zero}    _       = 0
  place-of {suc (suc n)} (inl _) = suc n
  place-of {suc (suc n)} (inr x) = place-of x

places : List (Var n) → List Nat
places []       = []
places (i ∷ others) = place-of i ∷ places others

-- The client's limits, those by region, the solves that are left, and each region with its own limits
record Seen : Set where
  constructor seen
  field
    own by-regions : Limits
    left           : Nat
    each-one       : List (List Nat × Limits)

-- The client looks at its limits after each solve.
module With (as : Family (Block j) n) where
  open Regional if-gaining 0 joint tuples as (each tuples as) upper-first (just 0) public

  ends : (budget : Nat) (parts : List Nat) → State × Nat
  ends b parts = spend-all parts (opening (Zeros.proved by-position as (all-pairs n)) b , 0)

  after : (budget : Nat) (parts : List Nat) → Seen
  after b parts = view (ends b parts)
    where
    told : List (List (Var _) × Limits) → List (List Nat × Limits)
    told []              = []
    told ((g , k) ∷ gs) = (places g , k) ∷ told gs
    view : State × Nat → Seen
    view (s , left) = seen (limits s) (regional s) left (told (each-region if-gaining (each tuples as) (its-ledger s) (regions (its-ledger s))))

module Five where
  x y z u v : Var 5
  x = inr (inr (inr (inr (inl tt))))
  y = inr (inr (inr (inl tt)))
  z = inr (inr (inl tt))
  u = inr (inl tt)
  v = inl tt

  one-of : List (Atom 5) → Block 5
  one-of cs = block 5 (((((tt , x) , y) , z) , u) , v) cs

  -- The two sides
  here there : List (Atom 5) → Block 5
  here  cs = one-of (u ≐ v ∷ cs)
  there cs = one-of (u ≢ v ∷ cs)
open Five

-- On one side y is 0, or x and y differ and z is 0. On the other one x is 0, or x and y are both 1.
four : Family (Block 5) 4
four = (((tt , there (y is false ∷ [])) , there (x ≢ y ∷ z is false ∷ [])) , here (x is false ∷ [])) , here (y ≐ x ∷ x is true ∷ [])

module W = With four

------------------------------------------------------------------------
-- 1. One pair is unknown

there-are : by-table four ≡ 22
there-are = refl

-- After one solve nobody knows yet whether the places 1 and 2 share something. So all four are one region, though three of the four pairs between the
-- sides are known to be empty. A region with all members tells nothing new.
one-unknown : W.after 0 (1 ∷ []) ≡ seen (from-to 12 24) (from-to 12 24) 0 ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 12 24) ∷ [])
one-unknown = refl

-- The next solve says that they don't. Place 2 is a region now, and only the limits by region know what that means.
then-empty : W.after 0 (2 ∷ []) ≡ seen (from-to 12 24) (from-to 16 24) 0 ((3 ∷ 1 ∷ 0 ∷ [] , from-to 8 16) ∷ (2 ∷ [] , from-to 8 8) ∷ [])
then-empty = refl

-- In the end the client knows the number by itself.
in-the-end : W.after 9 (99 ∷ []) ≡ seen (from-to 22 22) (from-to 22 22) 94 ((3 ∷ [] , from-to 4 4) ∷ (2 ∷ [] , from-to 8 8) ∷ (1 ∷ 0 ∷ [] , from-to 10 10) ∷ [])
in-the-end = refl

in-parts : W.after 9 (1 ∷ 0 ∷ 1 ∷ []) ≡ W.after 9 (2 ∷ [])
in-parts = refl

------------------------------------------------------------------------
-- 2. The ledger of a region. Four members, and two solved triples that are kept at the pair of the two newest members: one with place 0, one with
-- place 1. For the region of the places 0, 2 and 3 the first one is kept under the member's new name, and the second one is dropped.

private
  oldest second third newest : Var 4
  newest = inl tt
  third  = inr (inl tt)
  second = inr (inr (inl tt))
  oldest = inr (inr (inr (inl tt)))

  sizes : Family Nat 4
  sizes = ((((tt , 9) , 8) , 7) , 6)

its-members : List (Var 4)
its-members = newest ∷ third ∷ oldest ∷ []

two-triples : Ledger 4
two-triples = triple-solved (triple-solved (fresh sizes) second third newest 5) oldest third newest 4

all-thirds : thirds (look two-triples third newest) ≡ (oldest , 4) ∷ (second , 5) ∷ []
all-thirds = refl

for-the-region : look (part two-triples (as-family its-members)) (inr (inl tt)) (inl tt) ≡ cell 0 6 ((inr (inr (inl tt)) , 4) ∷ [])
for-the-region = refl
