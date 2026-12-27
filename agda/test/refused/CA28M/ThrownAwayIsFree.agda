{-# OPTIONS --safe --cubical-compatible #-}

-- The six visits of an unfinished record are said to cost nothing.
-- expect: UnequalTerms
-- because: 13 != 7 of type Nat
module CA28M.ThrownAwayIsFree where

open import Kics.Base
open import CA25P.Controls using (one-two)
open import CA28M.Client
open import CA28M.Controls

accepted : total (paying 13 4 one-two all-fail) ≡ 13
accepted = refl

refused : total (paying 13 4 one-two all-fail) ≡ 7
refused = refl
