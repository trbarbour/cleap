{-# OPTIONS --safe --cubical-compatible #-}

-- The rows of the paths one after the other are not the lexicographic table, though they are a permutation of it.
-- expect: UnequalTerms
-- because: by-path 3 xyz [] (ends 2 [] (tree three)) ≡ assignments 3 xyz []
module CA20C.LiteralOrder where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Ends using (ends)
open import CA20C.Order
open import CA20C.Controls

accepted : by-path 3 xyz [] (ends 2 [] (tree three)) ≡ path-order
accepted = refl

refused : by-path 3 xyz [] (ends 2 [] (tree three)) ≡ assignments 3 xyz []
refused = refl
