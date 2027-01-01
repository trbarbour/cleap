{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38D: the cap is used for a list of search results, in which the empty row is there twice. The theorem asks for a proof that no row is
-- repeated, and here there is none: the two places aren't the same.
-- expect: UnequalTerms
-- because: p != q of type
module CA38D.ForResults where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA15C.Finite using (size)
open import CA27F.Exact using (shown ; shown-lists)
open import CA27F.Union using (Block ; block ; power-of)
open import CA38D.Controls using (repeated)
open import CA38D.Universe using (no-more-rows)

-- The rows that the block shows, each once
rows : Block 0
rows = block 1 tt []

neighbour : size (shown rows) ≤ power-of 0
neighbour = no-more-rows (shown rows) (fst (shown-lists rows))

refused : size repeated ≤ power-of 0
refused = no-more-rows repeated λ _ p q → refl
