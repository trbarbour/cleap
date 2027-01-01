{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38D: the number of search results is said to be under the cap as well. There are two, and with no visible bit the cap is 1.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA38D.Above where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA15C.Finite using (size)
open import CA27F.Union using (block ; tuples)
open import CA38D.Cap using (below)
open import CA38D.Controls using (repeated)

-- The number of different rows is.
neighbour : tuples (block 1 tt []) ≤ below 0 2
neighbour = tt

refused : size repeated ≤ below 0 2
refused = tt
