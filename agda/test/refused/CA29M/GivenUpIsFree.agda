{-# OPTIONS --safe --cubical-compatible #-}

-- A record is given up for want of a place, and its four visits are left out of the count.
-- expect: UnequalTerms
-- because: 14 != 10 of type Nat
module CA29M.GivenUpIsFree where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Controls using (in-each-other ; second)
open import CA29M.Controls
open import CA29M.Scoped
open import CA29M.Tally

accepted : spent (of 4 14) ≡ 14
accepted = refl

refused : spent (of 4 14) ≡ 10
refused = refl
