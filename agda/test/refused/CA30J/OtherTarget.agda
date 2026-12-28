{-# OPTIONS --safe --cubical-compatible #-}

-- Seven rows were asked for and not four. The units left would be wrong.
-- expect: UnequalTerms
-- because: 7 != 4 of type Nat
module CA30J.OtherTarget where

open import Kics.Base
open import CA30J.Controls
open import CA30J.Tied

accepted : Saved four-of-deep
accepted = begin four-of-deep 2

refused : Saved four-of-deep
refused = begin seven-of-deep 2
