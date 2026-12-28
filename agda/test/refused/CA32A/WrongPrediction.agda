{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A: the prediction without connector is claimed for the problem with it.
-- expect: UnequalTerms
-- because: 0 != 1
module CA32A.WrongPrediction where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import CA32A.Loops

accepted : filled (3 *_) 4 4 2 ≡ (4 , 0) ∷ (1 , 1) ∷ []
accepted = refl

refused : filled (4 *_) 4 4 2 ≡ (4 , 0) ∷ (1 , 1) ∷ []
refused = refl
