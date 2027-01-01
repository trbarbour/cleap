{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N: three entries are more than 2, so one join isn't enough for all of them.
-- expect: UnequalTerms
-- because: !=
module CA37N.TooFewJoins where

open import Kics.Base
open import CA37N.Places
open import CA37N.Right using (steps)

accepted : steps (places (7 ∷ 8 ∷ [])) 0 ≡ 1
accepted = refl

refused : steps (places (7 ∷ 8 ∷ 9 ∷ [])) 0 ≡ 1
refused = refl
