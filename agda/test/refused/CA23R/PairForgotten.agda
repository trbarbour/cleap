{-# OPTIONS --safe --cubical-compatible #-}

-- The third search doesn't learn what the pair has decided.
-- expect: UnequalTerms
-- because: 0 != 4 of type Nat
module CA23R.PairForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA22J.Controls using (whole ; rereads)
open import CA23R.Routes
open import CA23R.Controls

accepted : size (answers (served (own-state rereads 3) 3)) ≡ size (answers (whole rereads 3))
accepted = refl

refused : size (answers (served (callers-state rereads 3) 3)) ≡ size (answers (whole rereads 3))
refused = refl
