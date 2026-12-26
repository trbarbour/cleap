{-# OPTIONS --safe --cubical-compatible #-}

-- The record is used although the first number 0 has decided the key of the second tree.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA23R.PermissionUnasked where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (decode)
open import CA20L.Controls using (size)
open import CA23R.Routes
open import CA23R.Controls

accepted : size (answers (decode (shared each-time 2 []))) ≡ 3
accepted = refl

refused : size (answers (decode (unasked 2))) ≡ 3
refused = refl
