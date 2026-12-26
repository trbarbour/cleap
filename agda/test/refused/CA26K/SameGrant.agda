{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26K: nothing received and one more unit of fuel don't fix the reply. The old fuel
-- does make a difference.
-- expect: UnequalTerms
-- because: [] != (2 , 0) ∷ []
module CA26K.SameGrant where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA26K.Remember using (granted; reply)

-- With one absolute limit there is no such difference.
accepted : answers (granted 2 2 1 0 0 2) ≡ answers (granted 2 2 1 0 1 1)
accepted = refl

wrong : answers (granted 2 2 1 0 0 1) ≡ answers (granted 2 2 1 0 1 1)
wrong = refl
