{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34K: a client whose ledger forgets pays again with each solve.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA34K.PaysOnce where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA34K.Once

open Forgets

accepted : size (pays 1) ≡ 1
accepted = refl

refused : size (pays 2) ≡ 1
refused = refl
