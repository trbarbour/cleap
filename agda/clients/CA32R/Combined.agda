{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R, what computes: CA32E's zeros, CA31R's solving in parts, and CA32D's upper limit in
-- one client. The zeros go into the ledger before the first solve. At each checkpoint the upper
-- limit is that of many earlier members, and which ones is a parameter, as in CA32D.
--
-- The questions are CA31R's as long as it has any. Only then come the triples that CA32D wants for
-- its choice. So with the same solves this client is never behind CA31R's (Right.agda).

module CA32R.Combined where

open import Kics.Base
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan using (in-order)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; module Solve)
open import CA31E.Resume using (unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Tight using (Step ; asked-in ; one-each)
open import CA32D.Many using (Choice ; many-limits ; asked-for)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros ; with-zeros)

private variable
  j n : Nat

module _ (which : Choice n) (ns : Family Nat n) where

  many-bounds : Ledger n → Limits
  many-bounds t = many-limits which ns t (planned t)

  -- The triples of the choice that can still make the upper limit smaller
  for-many : Ledger n → List (Question n)
  for-many t = asked-for which ns t (in-order (planned t) (everyone n)) []

  -- The second list counts only if the first one is empty.
  or-else : List (Question n) → List (Question n) → List (Question n)
  or-else []       rs = rs
  or-else (q ∷ qs) _  = q ∷ qs

  one-then-many : Ledger n → List (Question n)
  one-then-many t = or-else (one-each ns t) (for-many t)

module Combined (which : Choice n) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where

  open Clients Step (unasked ns) public
  open Between (many-bounds which ns) (asked-in ns) (one-then-many which ns) period public
  open Given (Solve.solved meet number xs ns) public

  -- `zs` are the pairs that are apart.
  start : Hints n → Client
  start zs = opened steps (with-zeros zs (fresh ns))

-- For blocks: the pairs `tried` are tested, and no solve is paid for that.
module _ (which : Choice n) (way : Way j) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where

  after-parts : List Nat → Family (Block j) n → Limits
  after-parts parts as = from (each tuples as) (Zeros.proved way as tried)
    where
    from : Family Nat n → Hints n → Limits
    from ns zs = C.best (fst (C.add-all parts (C.start zs , 0)))
      where
      module C = Combined which joint tuples as ns steps period
