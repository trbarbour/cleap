{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N: a join that is told a wrong number of entries on its left leads to another one. So the theorems ask for right numbers.
-- expect: UnequalTerms
-- because: !=
module CA37N.WrongCount where

open import Kics.Base
open import CA37N.Places

accepted : fetch (two 1 (one 10) (one 11)) 1 ≡ just 11
accepted = refl

refused : fetch (two 2 (one 10) (one 11)) 1 ≡ just 11
refused = refl
