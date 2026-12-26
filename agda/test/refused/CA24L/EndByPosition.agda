{-# OPTIONS --safe --cubical-compatible #-}

-- The rows of the request with the ends of the paths at the same positions: the second row has y true, and gets the end of a path with y false. The first row is right.
-- expect: UnequalTerms
-- because: by-position 2 xy 1 [] second-first 1 1 ≡
module CA24L.EndByPosition where

open import Kics.Base
open import CA24L.Slice
open import CA24L.Controls

accepted : by-position 2 xy 1 [] second-first 0 1 ≡ slice 2 xy 1 [] second-first 0 1
accepted = refl

refused : by-position 2 xy 1 [] second-first 1 1 ≡ slice 2 xy 1 [] second-first 1 1
refused = refl
