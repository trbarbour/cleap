{-# OPTIONS --safe --cubical-compatible #-}

-- The edges taken off may not close a cycle. Three blocks with the same two tuples: without all three edges of the triangle, nothing is left. In a triangle whose blocks share no tuple among all three, the same three edges may be taken off.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA29D.Cycle where

open import Kics.Base
open import CA29D.Controls

accepted : with-cycle chain ends (three x-true h-true unlike) ≡ by-table (three x-true h-true unlike)
accepted = refl

refused : with-cycle chain ends (three x-true x-true x-true) ≡ by-table (three x-true x-true x-true)
refused = refl
