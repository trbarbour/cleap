{-# OPTIONS --safe --cubical-compatible #-}

-- Only the splits are counted as looks. The six ends are looked at too.
-- expect: UnequalTerms
-- because: 0 != 6 of type Nat
module CA23K.EndsAreFree where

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

refused : inspect 10 4 one two ≡ apart 6 0
refused = refl
