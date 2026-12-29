{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: two answers to one question, where the last one is claimed to count.
-- expect: UnequalTerms
-- because: false != true
module CA33Q.LastAnswer where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA33Q.Names
open import CA33Q.Mapped

accepted : answer-to (said short 4 yes ∷ said short 4 no ∷ []) short 4 ≡ just false
accepted = refl

refused : answer-to (said short 4 yes ∷ said short 4 no ∷ []) short 4 ≡ just true
refused = refl
