{-# OPTIONS --safe --cubical-compatible #-}

-- The split that most rows reach may show less than another one.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA28F.WidestIsBest where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA23F.Interval using (_to_)
open import CA28F.Inspect
open import CA28F.Controls

accepted : interval 3 xyz leftmost 3 0 [] layered ≡ (3 to 7)
accepted = refl

refused : interval 3 xyz widest 3 0 [] layered ≡ (3 to 7)
refused = refl
