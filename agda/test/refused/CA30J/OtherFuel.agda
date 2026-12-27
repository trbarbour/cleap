{-# OPTIONS --safe --cubical-compatible #-}

-- The same reply after a search with other fuel. The status would be wrong.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA30J.OtherFuel where

open import Kics.Base
open import CA30J.Controls
open import CA30J.Tied

accepted : Saved (with-fuel 3)
accepted = begin (with-fuel 3) 0

refused : Saved (with-fuel 3)
refused = begin (with-fuel 0) 3
