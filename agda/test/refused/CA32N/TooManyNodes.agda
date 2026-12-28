{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N: two summaries with eight nodes are claimed to stay where seven are allowed.
-- expect: UnequalTerms
-- because: miss != hit
module CA32N.TooManyNodes where

open import Kics.Base
open import CA32N.Controls
open import CA32N.Shelf
open At

accepted : did 9 99 8 (first 9 99 8 (at-once 9) ∷ other 9 99 8 (at-once 9) ∷ first 9 99 8 (at-once 9) ∷ []) ≡ (miss , 5 , 1 , 2 , 5) ∷ (miss , 3 , 2 , 3 , 8) ∷ (hit , 0 , 2 , 3 , 8) ∷ []
accepted = refl

refused : did 9 99 7 (first 9 99 7 (at-once 9) ∷ other 9 99 7 (at-once 9) ∷ first 9 99 7 (at-once 9) ∷ []) ≡ (miss , 5 , 1 , 2 , 5) ∷ (miss , 3 , 1 , 1 , 3) ∷ (hit , 0 , 1 , 1 , 3) ∷ []
refused = refl
