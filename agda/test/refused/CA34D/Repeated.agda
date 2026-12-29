{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D: a triple question that names a member twice gets the number of a pair.
-- expect: UnequalTerms
-- because: 23 != 33 of type Nat
module CA34D.Repeated where

open import Kics.Base
open import CA30R.Spend using (triple)
open import CA32P.Escape using (p₂ ; p₃ ; p₄)
open import CA34D.Controls
open import CA34D.Same

accepted : answer-from different (triple p₃ p₄ p₂) ≡ 33
accepted = refl

refused : answer-from different (triple p₃ p₂ p₃) ≡ 33
refused = refl
