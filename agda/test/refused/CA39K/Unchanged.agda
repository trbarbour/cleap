{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA39K.Unchanged where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA38L.Controls using (module Alike ; module Late ; Shown)
open import CA39K.Controls using (module A ; module L ; one ; two)

neighbour : L.final (Late.client-after two) ≡ Shown.so-far (Late.after two)
neighbour = refl

refused : highest (A.final (Alike.client-after one)) ≡ highest (Shown.so-far (Alike.after one))
refused = refl
