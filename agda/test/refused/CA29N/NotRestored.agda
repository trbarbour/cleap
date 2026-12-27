{-# OPTIONS --safe --cubical-compatible #-}

-- The outer record is said to be lost behind an inner scope, so that the last success needs one more.
-- expect: UnequalTerms
-- because: 10 != 13 of type Nat
module CA29N.NotRestored where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done)
open import CA25P.Controls using (five-six)
open import CA28M.Client using (total)
open import CA28M.Controls using (out-and-in)
open import CA29N.Controls using (asking)

accepted : total (asking 99 4 [] out-and-in five-six) ≡ 10
accepted = refl

refused : total (asking 99 4 [] out-and-in five-six) ≡ 13
refused = refl
