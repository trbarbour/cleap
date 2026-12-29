{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C: a long piece with a charge of 4 in a run of 6, where 7 are needed.
-- expect: UnequalTerms
-- because: !=
module CA33C.TooDear where

open import Kics.Base
open import Kics.Runtime

open import CA33C.Written
open import CA33C.Right

accepted : ask-own 9 6 6 1 3 7 ≡ outcome ((6 , 0) ∷ (0 , 1) ∷ []) exhausted
accepted = refl

refused : ask-own 9 6 6 1 4 7 ≡ outcome ((6 , 0) ∷ (0 , 1) ∷ []) exhausted
refused = refl
