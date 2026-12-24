{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: a source term whose step returns the result for the predecessor, against a
-- program that returns the predecessor. Accepted with the right variable:
-- CA12E.Neighbours.predecessor°.
-- expect: UnequalTerms
-- because: z₁ != belowᴸ ((false ∷ []) ++ z) z₁
module CA12E.WrongPredecessor where

open import Kics.Base
open import Meaning.Demand using (Exp; ∅; _▸_; nat; var; here; failᵉ; rec)
open import CA12E.Quiet
open import CA12E.Produce
open import CA12E.Programs using (belowᴸ)

resultᴱ : Exp (∅ ▸ nat) nat
resultᴱ = rec (var here) failᵉ (var here)

wrong : Quiet resultᴱ belowᴸ
wrong = quietly-for [] belowᴸ resultᴱ
