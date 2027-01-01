{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a choice from before the last answer is recalled although nobody looked then
-- expect: UnequalTerms
-- because: 16 != 15
module CA37K.NeverLooked where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA32D.Many using (if-gaining)
open import CA36K.Controls using (sizes ; one-more)
open import CA37K.Controls
open import CA37K.Recall

accepted : highest (between (recalled if-gaining sizes noted-then one-more)) ≡ 15
accepted = refl

refused-one : highest (between (recalled if-gaining sizes (nothing-yet one-more) one-more)) ≡ 15
refused-one = refl
