{-# OPTIONS --safe --cubical-compatible #-}

-- One factor for each chosen position. It is wrong when one is the complement of another.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA26D.CoordinatesCounted where

open import Kics.Base
open import CA14C.Program using (_≠_)
open import CA20C.Controls using (xyz)
open import CA26D.Count
open import CA26D.Controls

accepted : by-coordinates 2 ≡ different-tuples 3 2 a-and-c [] xyz (a ≠ b ∷ [])
accepted = refl

refused : by-coordinates 2 ≡ different-tuples 3 2 a-and-c [] xyz (a ≠ c ∷ [])
refused = refl
