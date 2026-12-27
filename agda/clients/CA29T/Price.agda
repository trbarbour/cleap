{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T, what runs. A sequence of draws is a list of rows of keys, one row for each draw
-- `upTo n` (CA28C). Its bill is the sum of what CA28C says is left to pay for each. `drawn` is
-- the tree of a program that finishes one draw after the other. After each one a guard looks at
-- the values so far, and may stop the path there.
module CA29T.Price where

open import Kics.Base
open import Kics.Runtime using (ID; Supply; left; right; Decisions; decided; Tree; ret; fail; choice; _>>=ᵀ_)
open import CA18B.Hints using (size)
open import CA28C.Price using (ladder; rungs; remaining; charged; hidden)

Rows : Set
Rows = List (List ID)

module _ (δ : Decisions) where

  -- What is left to pay, the count of all open keys, and how many of these are hidden
  bill counted unseen : Rows → Nat
  bill []             = 0
  bill (is ∷ rows)    = remaining δ is + bill rows
  counted []          = 0
  counted (is ∷ rows) = charged δ is + counted rows
  unseen []           = 0
  unseen (is ∷ rows)  = hidden δ is + unseen rows

  private
    or-on : Maybe Bool → Nat → Nat → Nat
    or-on (just false) v w = v
    or-on (just true)  v w = w
    or-on nothing      v w = w

  -- The value of a draw if it goes on wherever nothing is decided
  farthest : List ID → Nat
  farthest []       = 0
  farthest (i ∷ is) = or-on (decided i δ) (suc (size is)) (farthest is)

-- All keys, one row after the other
joined : Rows → List ID
joined []          = []
joined (is ∷ rows) = is ++ joined rows

-- The draws of `upTo n` for each n, the first at the left supply and the others at the right
plan : List Nat → Supply → Rows
plan []       s = []
plan (n ∷ ns) s = ladder n (left s) ∷ plan ns (right s)

module _ {A : Set} (go : List Nat → Bool) (end : List Nat → A) where

  private
    if-go : Bool → Tree A → Tree A
    if-go true  T = T
    if-go false T = fail

  -- The values so far, with the last one first
  drawn : Rows → List Nat → Tree A
  next  : Rows → List Nat → Nat → Tree A
  drawn []          vs = ret (end vs)
  drawn (is ∷ rows) vs = rungs is >>=ᵀ next rows vs
  next rows vs v = if-go (go (v ∷ vs)) (drawn rows (v ∷ vs))

always : List Nat → Bool
always _ = true

-- Every draw is finished, whatever the values are.
forced : Rows → Tree (List Nat)
forced rows = drawn always (λ vs → vs) rows []
