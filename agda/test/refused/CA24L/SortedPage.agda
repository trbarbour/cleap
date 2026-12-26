{-# OPTIONS --safe --cubical-compatible #-}

-- The first two rows of the paths, sorted, aren't the first two rows of the request. All four rows, sorted, are the whole table.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA24L.SortedPage where

open import Kics.Base
open import CA24L.Slice
open import CA24L.Controls

accepted : sorted-page 2 xy 1 [] second-first 0 4 ≡ slice 2 xy 1 [] second-first 0 4
accepted = refl

refused : sorted-page 2 xy 1 [] second-first 0 2 ≡ slice 2 xy 1 [] second-first 0 2
refused = refl
