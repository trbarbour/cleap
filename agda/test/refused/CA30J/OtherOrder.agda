{-# OPTIONS --safe --cubical-compatible #-}

-- The widest split was opened first and not the leftmost. Both stand at 2 to 8.
-- expect: UnequalTerms
-- because: widest x != zero of type Nat
module CA30J.OtherOrder where

open import Kics.Base
open import CA28F.Inspect using (leftmost ; widest)
open import CA30J.Controls
open import CA30J.Tied

accepted : Saved (in-order leftmost)
accepted = more 1 (begin (in-order leftmost) 3)

refused : Saved (in-order leftmost)
refused = more 1 (begin (in-order widest) 3)
