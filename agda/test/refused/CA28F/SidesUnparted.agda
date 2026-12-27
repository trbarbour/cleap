{-# OPTIONS --safe --cubical-compatible #-}

-- A side of a split has only the rows with its bit. Without the decision both sides have all rows.
-- expect: UnequalTerms
-- because: 12 != 8 of type Nat
module CA28F.SidesUnparted where

open import Kics.Base
open import CA20C.Controls using (x ; xyz)
open import CA23F.Interval using (_to_)
open import CA28F.Inspect
open import CA28F.Controls

accepted : total (opened 3 xyz [] x wins (if-set x)) ≡ (8 to 8)
accepted = refl

refused : total (unparted 3 xyz [] wins (if-set x)) ≡ (8 to 8)
refused = refl
