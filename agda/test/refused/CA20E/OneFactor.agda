{-# OPTIONS --safe --cubical-compatible #-}

-- One factor for a whole search counts the alternative without local bits like the one that has two.
-- expect: UnequalTerms
-- because: 5 != 8 of type Nat
module CA20E.OneFactor where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA19D.Controls using (x-is)
open import CA20E.Controls

accepted : left (x-is true) widths ≡ 2
accepted = refl

refused : at-fuel 1 (x-is true) widths ≡ left (x-is true) widths * 4
refused = refl
