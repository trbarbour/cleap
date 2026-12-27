{-# OPTIONS --safe --cubical-compatible #-}

-- The key x is drawn at two positions, and it is one free class.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA25D.PositionsCounted where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA25D.Direct

accepted : classes 2 [] (x , y , tt) [] ≡ just 2
accepted = refl

refused : classes 2 [] (x , x , tt) [] ≡ just 2
refused = refl
