{-# OPTIONS --safe --cubical-compatible #-}

-- The two positions of one value swapped: the count is the same, and the listing
-- isn't the one by position. (Search.Consumer refutes that it could be.)
-- expect: UnequalTerms
-- because: turn j != j of type
module SwappedListing where

open import Kics.Base
open import Kics.Bag
open import Search.Certificate
open import Search.Consumer

same-count : copies two zeros ≡ 2
same-count = refl

accepted : ByPosition two zeros (to (enumerateS two tt zeros))
accepted j = by-position two tt zeros j

refused : ByPosition two zeros (to swapped)
refused j = by-position two tt zeros (to swap j)
