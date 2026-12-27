{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A: the family is claimed with one choice less. There CA19F refutes the branch too,
-- and doesn't know the status either.
-- expect: UnequalTerms
-- because: 5 != 6
module CA27A.OneShorter where

open import Kics.Base
open import CA27A.Right

accepted : Parts 3 2
accepted = critical 3 2 refl

wrong : Parts 2 2
wrong = critical 2 2 refl
