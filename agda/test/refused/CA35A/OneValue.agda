{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35A: "y isn't x" is taken for "y isn't 1". Then x = y = 2 would still pay 7.
-- expect: UnequalTerms
-- because: [] != (4 , 0) ∷ []
module CA35A.OneValue where

open import Kics.Base
open import Kics.Runtime
open import CA35A.Controls

accepted : last not-equal 4 0 9 ≡ outcome [] exhausted
accepted = refl

refused : last not-equal 7 0 9 ≡ outcome ((4 , 0) ∷ []) exhausted
refused = refl
