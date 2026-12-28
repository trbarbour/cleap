{-# OPTIONS --safe --cubical-compatible #-}

-- Two requests have the same first answer. If the second session is taken for one of the first one's family, it says 11 to number 1, where its own request says 12.
-- expect: UnequalTerms
-- because: 11 != 12 of type Nat
module CA31L.AlikeSoFar where

open import Kics.Base
open import CA29I.Controls using (gave)
open import CA30K.Pool using (lookup)
open import CA31L.Controls using (says ; both-asked ; taken-for-kin)

accepted : says (lookup 1 1) both-asked ≡ gave (just 12)
accepted = refl

refused : says (lookup 1 1) (taken-for-kin both-asked) ≡ gave (just 12)
refused = refl
