{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B: the status needs every key of the numbers in the solver's list. Without the
-- keys of `y`, no proof that the list has them goes through.
-- expect: UnequalTerms
-- because: false != true
module CA18B.MissingKey where

open import Kics.Base
open import CA18B.Hints
open import CA18B.Justified
open import CA18B.Payment

accepted : Coveredᴺ (keys-of 1 1) (twos 1)
accepted = (inr (inl tt) , refl) , tt , tt

wrong : Coveredᴺ (keysᴺ (ones 1)) (twos 1)
wrong = (inl tt , refl) , tt , tt
