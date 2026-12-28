{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32F, what computes: CA31R's client for solves given in parts, with CA31F's sweep after
-- each solved pair. The sweep belongs to the answer. So a client never waits between a solve and
-- its sweep, and the checkpoints are counted in solves, however these are divided.
--   Questions that a sweep has answered are passed over like the solved ones.

module CA32F.Sweeping where

open import Kics.Base
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA31E.Resume using (unasked)
open import CA31F.Sweep using (Rule ; module Swept)
open import CA31R.Client
open import CA31R.Tight using (Step ; bounds ; asked-in ; one-each)

module Sweeping {n : Nat} {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n)
                (rule : Rule) (steps : List Step) (period : Maybe Nat) where

  open Clients Step (unasked ns) public
  open Between (bounds ns) (asked-in ns) (one-each ns) period public hiding (opened)
  open Given (Swept.answered meet number xs ns rule) public

  start : Client
  start = next steps (fresh ns) (bounds ns (fresh ns))

module Opened {X : Set} (meet : X → X → X) (number : X → Nat) (rule : Rule) (steps : List Step) (period : Maybe Nat) where

  after-parts : {n : Nat} → List Nat → Family X n → Limits
  after-parts {n} as xs = from (each number xs)
    where
    from : Family Nat n → Limits
    from ns = S.best (fst (S.add-all as (S.start , 0)))
      where
      module S = Sweeping meet number xs ns rule steps period

module Blocks {j : Nat} = Opened {Block j} joint tuples
