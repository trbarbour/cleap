{-# OPTIONS --safe --cubical-compatible #-}

-- The row at position 5 of the lexicographic table is not the one at position 5 of the paths. At position 4 they agree.
-- expect: UnequalTerms
-- because: lexicographic-at 3 xyz [] 5 ≡
module CA21G.LexicographicSelector where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Ends using (ends)
open import CA20C.Order using (by-path)
open import CA20C.Controls using (xyz ; three)
open import CA21G.Exact
open import CA21G.Controls

accepted : lexicographic-at 3 xyz [] 4 ≡ by-path 3 xyz [] (ends 2 [] (tree three)) ! 4
accepted = refl

refused : lexicographic-at 3 xyz [] 5 ≡ by-path 3 xyz [] (ends 2 [] (tree three)) ! 5
refused = refl
