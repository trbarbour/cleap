{-# OPTIONS --safe --cubical-compatible #-}

-- The sixth row of the path order is 110, and that of the table in the order of the rows is 101.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA23H.LexicographicPage where

open import Kics.Base
open import CA14C.Program using (map)
open import CA20C.Controls using (xyz)
open import CA23H.Controls

accepted : map fst (of-three 3 2) ≡ lexicographic-page 3 xyz [] 3 2
accepted = refl

refused : map fst (of-three 3 3) ≡ lexicographic-page 3 xyz [] 3 3
refused = refl
