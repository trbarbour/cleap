{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36R: a pair was paid before the count began, but its answer isn't in the ledger. Then it would be paid again.
-- expect: UnequalTerms
-- because: 0 != 4 of type Nat
module CA36R.PaidTwice where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (joint ; tuples)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; from-to ; fresh)
open import CA30R.Spend using (Question ; pair ; module Solve)
open import CA31E.Once using (AllUnlike)
open import CA35R.Controls using (in-a-ring)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client
open import CA36R.Once using (threes-once)

private
  ns = each tuples in-a-ring
  open Solve joint tuples in-a-ring ns using (solved)
  open Turns by-frequency in-a-ring ns

  both : Question 4
  both = pair (inr (inl tt)) (inl tt)

  counted : Ledger 4 → List (Question 4)
  counted t = paid (turns ((99 , 99) ∷ []) (begin t (from-to 0 16) (both ∷ [])))

neighbour : AllUnlike (counted (solved (fresh ns) both))
neighbour = threes-once by-frequency in-a-ring ns (solved (fresh ns) both) (from-to 0 16) (both ∷ []) ((refl , refl) , tt) (tt , tt) ((99 , 99) ∷ [])

refused : AllUnlike (counted (fresh ns))
refused = threes-once by-frequency in-a-ring ns (fresh ns) (from-to 0 16) (both ∷ []) ((refl , refl) , tt) (tt , tt) ((99 , 99) ∷ [])
