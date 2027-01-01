{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that the best number of all looks is as good as the memory
-- expect: UnequalTerms
-- because: 30 != 29
module CA37K.NumberEnough where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA32D.Many using (if-gaining)
open import CA37K.Controls
open import CA37K.Recall

accepted : highest (between (Six.look-at noted-pairs second-answer)) ≡ 29
accepted = refl

refused-one : highest (Six.client-at second-answer) ≡ 29
refused-one = refl
