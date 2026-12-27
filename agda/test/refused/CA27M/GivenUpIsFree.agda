{-# OPTIONS --safe --cubical-compatible #-}

-- The entry of the record that is given up is left out of the count.
-- expect: UnequalTerms
-- because: 4 != 3 of type Nat
module CA27M.GivenUpIsFree where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Account
open import CA27M.Controls
open import CA27M.Live hiding (refused)

accepted : all-made (of 4) ≡ 4
accepted = refl

refused : all-made (of 4) ≡ 3
refused = refl
