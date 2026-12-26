{-# OPTIONS --safe --cubical-compatible #-}

-- A key that only the caller asks for gives more assignments, and no other tuple.
-- expect: UnequalTerms
-- because: 8 != 4 of type Nat
module CA26D.OutsideCounted where

open import Kics.Base
open import CA14C.Program using (_≐_)
open import CA20C.Controls using (xyz)
open import CA26D.Count
open import CA26D.Controls

accepted : assignments (counted 3 xyz 3 2 a-and-c [] xyz (a ≐ b ∷ [])) ≡ tuples (counted 3 xyz 3 2 a-and-c [] xyz (a ≐ b ∷ []))
accepted = refl

refused : assignments (counted 4 w 3 2 a-and-c [] xyz (a ≐ b ∷ [])) ≡ tuples (counted 4 w 3 2 a-and-c [] xyz (a ≐ b ∷ []))
refused = refl
