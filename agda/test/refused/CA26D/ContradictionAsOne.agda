{-# OPTIONS --safe --cubical-compatible #-}

-- With no position chosen a contradiction has no tuple, not the empty one.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA26D.ContradictionAsOne where

open import Kics.Base
open import CA14C.Program using (_≐_ ; _≠_)
open import CA20C.Controls using (xyz)
open import CA26D.Count
open import CA26D.Controls

accepted : different-tuples 3 0 tt [] xyz (a ≐ b ∷ []) ≡ 1
accepted = refl

refused : different-tuples 3 0 tt [] xyz (a ≐ b ∷ a ≠ b ∷ []) ≡ 1
refused = refl
