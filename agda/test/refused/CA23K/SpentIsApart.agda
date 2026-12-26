{-# OPTIONS --safe --cubical-compatible #-}

-- The looks run out before the common key, and the product is used all the same.
-- expect: UnequalTerms
-- because: 12 != 9 of type Nat
module CA23K.SpentIsApart where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA23K.Bounded
open import CA23K.Controls using (one ; two)
open import CA23K.Inspect
open import CA23K.Shapes

accepted : size (answers (Pairs.bounded 9 100 9 [] one (late 2))) ≡ 9
accepted = refl

refused : size (answers (pairs 9 [] one (late 2))) ≡ 9
refused = refl
