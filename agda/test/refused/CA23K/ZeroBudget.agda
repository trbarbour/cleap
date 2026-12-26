{-# OPTIONS --safe --cubical-compatible #-}

-- Two trees without a split are separate, but nothing was looked at.
-- expect: UnequalTerms
-- because: no-looks 0 != apart 0 0 of type Finding
module CA23K.ZeroBudget where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA23K.Bounded
open import CA23K.Controls using (one ; two)
open import CA23K.Inspect
open import CA23K.Shapes

accepted : inspect 2 0 (ret 1) (ret 2) ≡ apart 0 0
accepted = refl

refused : inspect 0 0 (ret 1) (ret 2) ≡ apart 0 0
refused = refl
