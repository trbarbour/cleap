{-# OPTIONS --safe --cubical-compatible #-}

-- If x is false the two clauses ask for y and for its opposite.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA24S.ContradictionCounted where

open import Kics.Base
open import CA23I.Controls using (one-bit ; x-or-y ; x-or-not-y ; not-x-or-y ; z-or-not-y ; xz-are ; chosen)
open import CA24S.Controls

accepted : at-fuel 1 (xz-are false false) (chosen (one-bit (x-or-y ∷ x-or-y ∷ []))) ≡ 1
accepted = refl

refused : at-fuel 1 (xz-are false false) (chosen (one-bit (x-or-y ∷ x-or-not-y ∷ []))) ≡ 1
refused = refl
