{-# OPTIONS --safe --cubical-compatible #-}

-- A stopped path owes the conditions that came while it waited.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA18C.ForgottenCondition where

open import Kics.Base
open import Kics.Bag using (each)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole
open import CA18C.Controls

accepted : length (each (each (map (narrow 3 1 (seen-is true)) (start-account 2 mixed)) (onward 3 1 1)) (tagged-rows 3 1)) ≡ 1
accepted = refl

refused : length (each (each (map (λ e → forgetful (narrow 3 1 (seen-is true) e)) (start-account 2 mixed)) (onward 3 1 1)) (tagged-rows 3 1)) ≡ 1
refused = refl
