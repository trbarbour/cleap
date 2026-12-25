{-# OPTIONS --safe --cubical-compatible #-}

-- One parent and two bits, but three children: the solver's count is not the product.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA18H.MultipliedAnyway where

open import Kics.Base
open import CA15C.Signature using (Counts)
open import CA18H.Lists using (_*_)
open import CA18H.Controls

accepted : Counts Extra.space Extra.solver 1 (Extra.longer zero (Extra.every zero)) (1 * 3)
accepted = extra-three

refused : Counts Extra.space Extra.solver 1 (Extra.longer zero (Extra.every zero)) (1 * 2)
refused = extra-three
