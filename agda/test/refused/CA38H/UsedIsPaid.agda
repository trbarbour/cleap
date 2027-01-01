{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a known answer that was used is a solve that was paid
-- expect: UnequalTerms
-- because: 7 != 10
module CA38H.UsedIsPaid where

open import Kics.Base
open import CA38H.Controls
open import CA38H.View

told-one : Shown
told-one = told ((two 0 1 , 0) ∷ []) one-apart plenty

accepted : Shown.solves told-one + Shown.used told-one ≡ 10
accepted = refl

refused-one : Shown.solves told-one ≡ 10
refused-one = refl
