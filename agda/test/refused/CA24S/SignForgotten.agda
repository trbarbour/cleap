{-# OPTIONS --safe --cubical-compatible #-}

-- The clause asks for its private bit only where its common literal fails.
-- expect: UnequalTerms
-- because: 4 != 6 of type Nat
module CA24S.SignForgotten where

open import Kics.Base
open import CA23I.Controls using (one-bit ; x-or-y ; x-or-not-y ; not-x-or-y ; z-or-not-y ; xz-are ; chosen)
open import CA24S.Controls

accepted : at-fuel 1 [] (chosen (one-bit (x-or-y ∷ []))) ≡ 6
accepted = refl

refused : count-with unsigned [] (one-bit (x-or-y ∷ [])) ≡ 6
refused = refl
