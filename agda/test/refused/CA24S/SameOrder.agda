{-# OPTIONS --safe --cubical-compatible #-}

-- The cases list the rows with x true first. The specification lists those with x false first.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA24S.SameOrder where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA23I.Controls using (one-bit ; x-or-y)
open import CA24S.Controls

accepted : size (by-case (one-bit (x-or-y ∷ []))) ≡ size (in-order (one-bit (x-or-y ∷ [])))
accepted = refl

refused : by-case (one-bit (x-or-y ∷ [])) ≡ in-order (one-bit (x-or-y ∷ []))
refused = refl
