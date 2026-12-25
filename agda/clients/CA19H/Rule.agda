{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, the rule for the status of a payment query. It gets the two bounds and the
-- fuel, and no tree, so by its type it can't walk one.
module CA19H.Rule where

open import Kics.Base
open import Kics.Runtime using (Status)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (ended)

-- One unit of fuel for each number of coins from 1 up to each bound
rule : (b c fuel : Nat) → Status
rule b c fuel = ended ((b + c) ≤ᵇ fuel)
