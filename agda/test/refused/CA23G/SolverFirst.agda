{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G: the solver is asked before the draw is paid. It finds no solution, so the
-- status is said to be `exhausted`. The search stops at the draw.
-- expect: UnequalTerms
-- because: Kics.Runtime.exhausted != Kics.Runtime.cut of type
module CA23G.SolverFirst where

open import Kics.Base
open import Kics.Runtime using (search ; status)
open import CA14C.Program using (Bits)
open import CA19B.Plan
open import CA19B.Controls using (a ; contrary)
open import CA23G.Reader
open import CA23G.Controls using (solver-first)

plan : Plan (Bits 1)
plan = block 1 (a , tt) contrary λ ρ → ρ

accepted : ends 0 [] plan ≡ status (search 0 [] (tree plan))
accepted = refl

wrong : solver-first 0 [] plan ≡ status (search 0 [] (tree plan))
wrong = refl
