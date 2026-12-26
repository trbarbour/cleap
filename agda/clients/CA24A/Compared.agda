{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24A, for comparison only: two guards that are wrong on purpose. Everything else is
-- CA24A.Declining's own.
--
--   late    begins again first and compares then. It says `declined`, but the session is gone
--   stale   compares the credit with the number given at first, and not with the present one
module CA24A.Compared where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Agda.Builtin.Nat using (_<_)
open import CA23D.Limited
open import CA24A.Declining

private variable
  A S : Set

module _ (build : S → Tree A) (first : Nat) (s : S) where

  late : Event → Client A → Guarded A
  late (move-to h) c@(client T C (ready _ _)) = by (C < T) (step build first s (move-to h) c)
    where
    by : Bool → Step A → Guarded A
    by true  (_ costing _ then c) = unmoved c
    by false m                    = let-through m
  late e c = let-through (step build first s e c)

  stale : (given : Nat) → Event → Client A → Guarded A
  stale given (move-to h) c@(client T C (ready _ _)) = guard when-ready build first s (C < given) (move-to h) c
  stale given e c = let-through (step build first s e c)

see-by  : (Event → Client A → Guarded A) → List Event → Client A → List (Seen A × Nat)
then-by : (Event → Client A → Guarded A) → List Event → Guarded A → List (Seen A × Nat)
see-by f []       c = []
see-by f (e ∷ es) c = then-by f es (f e c)
then-by f es (o charging n leaving c) = (o , n) ∷ see-by f es c
