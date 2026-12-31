{-# OPTIONS --safe --cubical-compatible #-}

-- The print of one display beside another display. `CA36I.Bound.bound` is the neighbour that is accepted.
-- expect: MismatchedProjectionsError
-- because: checking that the expression Bound-queries.print bound has
module CA36I.OtherDisplay where

open import CA35I.Bundles
open import CA36I.Layouts
open import CA36I.Bound

false-print : Bound-queries
false-print = record { Query = Bundle ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = tree-of ; display = row-as (z-first in-notation bare) ; print = Bound-queries.print bound }
