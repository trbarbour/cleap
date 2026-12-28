{-# OPTIONS --safe --cubical-compatible #-}

-- The code compared at each piece, and not before the first one. Without a demand there is no piece, and another code gets through.
-- expect: UnequalTerms
-- because: != nothing of type Maybe Ticket
module CA32J.CheckedByPiece where

open import Kics.Base
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Controls using (deep-code ; other-code)
open import CA32J.Pieces

open Desk book
open Batches book

by-piece : Code → List (List Nat) → Ticket → Maybe Ticket
by-piece c []         T = just T
by-piece c (ks ∷ kss) T = go (batch short c ks T)
  where
  go : Maybe Served → Maybe Ticket
  go nothing             = nothing
  go (just (served _ U)) = by-piece c kss U

asked : Code → List Nat → Maybe Ticket
asked c ks = by (issue deep-code 0)
  where
  by : Maybe Ticket → Maybe Ticket
  by nothing  = nothing
  by (just T) = by-piece c (in-pieces 2 ks) T

accepted : asked other-code (0 ∷ []) ≡ nothing
accepted = refl

refused : asked other-code [] ≡ nothing
refused = refl
