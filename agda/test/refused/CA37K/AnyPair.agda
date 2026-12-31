{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a memory alone never gets wider, also after a new pair
-- expect: UnequalTerms
-- because: 7 != 6
module CA37K.AnyPair where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA32D.Many using (if-gaining)
open import CA37K.Controls
open import CA37K.Recall

accepted : highest (between (looked if-gaining Four.numbers-of noted-five all-six)) ≡ 6
accepted = refl

refused-one : highest (between (Four.look-at (memory noted-five) all-six)) ≡ 6
refused-one = refl
