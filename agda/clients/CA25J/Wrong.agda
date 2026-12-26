{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25J, for comparison only: two clients that are WRONG ON PURPOSE.
--
--   by-the-grant   CA24B's walk as it stands. When the search is over too early, it doesn't
--                  know how many transitions were made, and charges all that it was granted
--   refreshing     a move gives back the credit that the client had at first
module CA25J.Wrong where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Agda.Builtin.Nat using (_-_)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA23D.Limited
open import CA24A.Declining using (Seen; Guarded; _charging_leaving_; while-able; declines; unmoved; let-through)
open import CA24B.Checking using (stretch-in)
open import CA25J.Frugal

private variable
  A S : Set

module _ (build : S → Tree A) (first : Nat) (s : S) where

  by-the-grant : Event → Client A → Guarded A
  by-the-grant (work w) (client T C (replaying h r x)) = by (granted w C (suc r))
    where
    by : Nat → Guarded A
    by n = let-through (paid (stretch-in h n x))
      where
      paid : Maybe (SessionIn h A) → Step A
      paid (just y) = walked h T C (suc r) n (came y)
      paid nothing  = too-far T C n
  by-the-grant e c = safely build first s e c

  refreshing : (given : Nat) → Event → Client A → Guarded A
  refreshing given (move-to h) (client T C (ready _ _)) = let-through (told 0 (begun build first s h T given))
  refreshing given e c = safely build first s e c

watch-by      : (Event → Client A → Guarded A) → List Event → Client A → List (Seen A × Nat)
watch-by-then : (Event → Client A → Guarded A) → List Event → Guarded A → List (Seen A × Nat)
watch-by f []       c = []
watch-by f (e ∷ es) c = watch-by-then f es (f e c)
watch-by-then f es (o charging n leaving c) = (o , n) ∷ watch-by f es c
