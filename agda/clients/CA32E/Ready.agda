{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E, what computes: the pairs that a way proves to be apart go into the ledger as zeros
-- before the first solve. Then CA31R's client starts from this ledger. Its first round has the
-- caller's hints, as in CA31P, and after them come the rounds that the caller chooses.
--
-- The caller names the pairs that are tried. A pair whose test fails is left as it is, and is
-- solved later if a round asks for it.

module CA32E.Ready where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; module Solve)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints ; asked-first)
open import CA31R.Client
open import CA31R.Tight using (Step ; bounds ; asked-in ; one-each)
open import CA32E.Apart

private variable
  j n : Nat

-- Every two members once, the later one first
all-pairs : (n : Nat) → Hints n
all-pairs zero    = []
all-pairs (suc n) = with-newest (names n)  (older (all-pairs n))
  where
  names : (m : Nat) → List (Var m)
  names zero    = []
  names (suc m) = inl tt ∷ up (names m)
    where
    up : List (Var m) → List (Var (suc m))
    up []       = []
    up (i ∷ is) = inr i ∷ up is

  older : Hints n → Hints (suc n)
  older []             = []
  older ((a , b) ∷ ps) = (inr a , inr b) ∷ older ps

  with-newest : List (Var n) → Hints (suc n) → Hints (suc n)
  with-newest []       ps = ps
  with-newest (i ∷ is) ps = (inl tt , inr i) ∷ with-newest is ps

-- Those of the pairs that the way proves to be apart. Each block is looked at once.
module Zeros (way : Way j) where

  proved-with : Family (Sight way) n → Hints n → Hints n
  proved-with s []             = []
  proved-with s ((a , b) ∷ ps) = choose (apart way (at s a) (at s b)) ((a , b) ∷ proved-with s ps) (proved-with s ps)

  proved : Family (Block j) n → Hints n → Hints n
  proved as = proved-with (each (sight way) as)

with-zeros : Hints n → Ledger n → Ledger n
with-zeros []             t = t
with-zeros ((a , b) ∷ ps) t = with-zeros ps (pair-solved t a b 0)

------------------------------------------------------------------------
-- The client. `nothing` is the round with the hints.

asked-with : Hints n → Family Nat n → Maybe Step → Ledger n → List (Question n)
asked-with hs ns nothing     t = asked-first hs
asked-with hs ns (just step) t = asked-in ns step t

hints-first : List Step → List (Maybe Step)
hints-first steps = nothing ∷ rest steps
  where
  rest : List Step → List (Maybe Step)
  rest []       = []
  rest (s ∷ ss) = just s ∷ rest ss

module Prepared {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (hs : Hints n) (steps : List Step) (period : Maybe Nat) where

  open Clients (Maybe Step) (unasked ns) public
  open Between (bounds ns) (asked-with hs ns) (one-each ns) period public
  open Given (Solve.solved meet number xs ns) public

  -- `zs` are the pairs that are apart.
  start : Hints n → Client
  start zs = opened (hints-first steps) (with-zeros zs (fresh ns))

-- For blocks: the pairs `tried` are tested, and no solve is paid for that.
module _ (way : Way j) (tried hs : Hints n) (steps : List Step) (period : Maybe Nat) where

  after-parts : List Nat → Family (Block j) n → Limits
  after-parts parts as = from (each tuples as) (Zeros.proved way as tried)
    where
    from : Family Nat n → Hints n → Limits
    from ns zs = P.best (fst (P.add-all parts (P.start zs , 0)))
      where
      module P = Prepared joint tuples as ns hs steps period
