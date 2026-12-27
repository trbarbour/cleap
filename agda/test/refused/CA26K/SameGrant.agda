{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26K: nothing received and one more unit of fuel don't fix the reply. The old fuel
-- does make a difference.
-- expect: UnequalTerms
-- because: 0 != 1
module CA26K.SameGrant where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA13D.General using (size)
open import CA26K.Remember using (granted)

-- If the fuel comes to the same, there is no such difference.
accepted : size (answers (granted 2 2 1 0 0 2)) ≡ size (answers (granted 2 2 1 0 1 1))
accepted = refl

wrong : size (answers (granted 2 2 1 0 0 1)) ≡ size (answers (granted 2 2 1 0 1 1))
wrong = refl
