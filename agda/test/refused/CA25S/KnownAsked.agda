{-# OPTIONS --safe --cubical-compatible #-}

-- If x is true, the clause on x holds and doesn't ask for its private bit.
-- expect: UnequalTerms
-- because: 3 != 6 of type Nat
module CA25S.KnownAsked where

open import Kics.Base
open import CA23I.Controls using (chosen)
open import CA25S.Controls

accepted : wrongly always-asked (x-is false) (chosen apart) ≡ at-fuel 1 (x-is false) (chosen apart)
accepted = refl

refused : wrongly always-asked (x-is true) (chosen apart) ≡ at-fuel 1 (x-is true) (chosen apart)
refused = refl
