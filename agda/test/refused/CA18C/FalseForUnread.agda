{-# OPTIONS --safe --cubical-compatible #-}

-- The path didn't read `y`, and the caller asks for `true` there.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA18C.FalseForUnread where

open import Kics.Base
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole
open import CA18C.Controls

accepted : derivations (map (narrow 3 1 (seen-is true)) (start-account 1 again)) ≡ 1
accepted = refl

refused : derivations (map (λ e → narrow 3 1 (seen-is true) (hasty e)) (start-account 1 again)) ≡ 1
refused = refl
