{-# OPTIONS --safe --cubical-compatible #-}

-- A record without an answer is said to cost nothing beyond the keys.
-- expect: UnequalTerms
-- because: 14 != 7 of type Nat
module CA28M.EmptyIsFree where

open import Kics.Base
open import CA25P.Controls using (one-two)
open import CA28M.Client
open import CA28M.Controls

accepted : total (paying 99 4 one-two all-fail) ≡ 14
accepted = refl

refused : total (paying 99 4 one-two all-fail) ≡ 7
refused = refl
