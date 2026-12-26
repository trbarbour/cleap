{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23D, for comparison only: a client that is wrong on purpose, and a small tree. A
-- move gives this client its whole credit back, as if the credit belonged to the session.
-- Everything else is CA23D.Limited's own step.
module CA23D.Compared where

open import Kics.Base
open import Kics.Runtime using (Tree; ID; ret; choice; fail; left; right)
open import CA23D.Limited

private variable
  A S : Set

-- The tree of nine transitions of CA21B's examples, without the proofs beside it.
nine : Tree Nat
nine = choice a (choice b (choice c (ret 1) fail) fail) (ret 2)
  where
  a b c : ID
  a = []
  b = left []
  c = right []

module _ (credit : Nat) (build : S → Tree A) (first : Nat) (s : S) where

  step-reset : Event → Client A → Step A
  step-reset (move-to h) (client T _ z) = step build first s (move-to h) (client T credit z)
  step-reset e           c              = step build first s e c

  show-reset : List Event → Client A → List (Shown A × Nat)
  then-reset : List Event → Step A → List (Shown A × Nat)
  show-reset []       c = []
  show-reset (e ∷ es) c = then-reset es (step-reset e c)
  then-reset es (o costing n then c) = (o , n) ∷ show-reset es c

-- All charges of what was shown.
total : List (Shown A × Nat) → Nat
total []             = 0
total ((_ , n) ∷ os) = n + total os
