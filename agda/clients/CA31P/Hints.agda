{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31P, what computes: CA30R with a first round that the caller chooses. A hint is a pair of
-- names and no number, so all it can do is to say which question comes next. The hints that
-- are open are solved in the caller's order. After them come CA30R's other two rounds. A block
-- paired with itself is left out.
module CA31P.Hints where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; star ; others ; along-plan ; module Solve)

private variable
  n : Nat

Hints : Nat → Set
Hints n = List (Var n × Var n)

asked-first : Hints n → List (Question n)
asked-first []             = []
asked-first ((a , b) ∷ hs) = choose (same a b) (asked-first hs) (pair a b ∷ asked-first hs)

-- The caller thinks that neighbours in this order share much.
adjacent : List (Var n) → Hints n
adjacent []       = []
adjacent (a ∷ as) = from a as
  where
  from : Var _ → List (Var _) → Hints _
  from a []       = []
  from a (b ∷ bs) = (a , b) ∷ from b bs

module Hinted {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  open Solve meet number xs ns using (Run ; round ; begin)

  -- Any questions first
  with-first : List (Question n) → Nat → Run
  with-first qs allowed = round along-plan (round others (round (λ _ _ → qs) (begin allowed)))

  hinted : Hints n → Nat → Run
  hinted hs = with-first (asked-first hs)

module Blocks {j n : Nat} (hs : Hints n) (allowed : Nat) (as : Family (Block j) n) where

  bounded : Limits
  bounded = from (each tuples as)
    where
    from : Family Nat n → Limits
    from ns = Solve.Run.known (Hinted.hinted joint tuples as ns hs allowed)
