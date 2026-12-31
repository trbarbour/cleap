{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N, what computes, first part: a list as a tree, in which the entry with a given number is found in few steps. Neighbours are joined two
-- by two, and then the results, until one tree is left. Each join knows how many entries are on its left. No entry is looked at, neither when the
-- tree is made nor when another one is found.
module CA37N.Places where

open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Base

data Places (A : Set) : Set where
  empty : Places A
  one   : A → Places A
  two   : (on-the-left : Nat) → Places A → Places A → Places A

private variable
  A : Set

mutual

  fetch : Places A → Nat → Maybe A
  fetch empty       i       = nothing
  fetch (one x)     zero    = just x
  fetch (one x)     (suc _) = nothing
  fetch (two k l r) i       = on-side k l r i (i < k)

  on-side : Nat → Places A → Places A → Nat → Bool → Maybe A
  on-side k l r i true  = fetch l i
  on-side k l r i false = fetch r (i - k)

------------------------------------------------------------------------
-- Making it

-- A tree and how many entries it has
data Sized (A : Set) : Set where
  sized : Nat → Places A → Sized A

each-alone : List A → List (Sized A)
each-alone []       = []
each-alone (x ∷ xs) = sized 1 (one x) ∷ each-alone xs

two-by-two : List (Sized A) → List (Sized A)
two-by-two (sized a s ∷ sized b t ∷ ts) = sized (a + b) (two a s t) ∷ two-by-two ts
two-by-two ts                           = ts

-- One behind the other. It is right as well, but not flat. It never comes to this, since the rounds are enough.
in-a-row : List (Sized A) → Places A
in-a-row []               = empty
in-a-row (sized a t ∷ ts) = two a t (in-a-row ts)

up : (rounds : Nat) → List (Sized A) → Places A
up _       []               = empty
up _       (sized _ t ∷ []) = t
up zero    ts               = in-a-row ts
up (suc f) ts               = up f (two-by-two ts)

how-many : List A → Nat
how-many []       = 0
how-many (_ ∷ xs) = suc (how-many xs)

places : List A → Places A
places xs = up (how-many xs) (each-alone xs)
