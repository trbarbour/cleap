{-# OPTIONS --safe --cubical-compatible #-}

-- A row counts the other references. If the session that asks is counted too, five places are charged after both sessions are released.
-- expect: UnequalTerms
-- because: 5 != 0 of type Nat
module CA32K.AskerCounted where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA32K.Controls using (new-row ; after-both)

accepted : after-both (new-row (λ n → n - 1)) ≡ 0
accepted = refl

refused : after-both (new-row (λ n → n)) ≡ 0
refused = refl
