{-# OPTIONS --safe --cubical-compatible #-}

-- Four units of fuel finish the search, so four looks should do for the test.
-- expect: UnequalTerms
-- because: no-looks 4 != apart 0 0 of type Finding
module CA23K.FuelIsEnough where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA23K.Bounded
open import CA23K.Controls using (one ; two)
open import CA23K.Inspect
open import CA23K.Shapes

accepted : inspect 10 4 one two ≡ apart 0 0
accepted = refl

refused : inspect 4 4 one two ≡ apart 0 0
refused = refl
