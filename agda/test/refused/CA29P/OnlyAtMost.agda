{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P: one test for "at most" is as fast, but it doesn't agree with CA27L's comparison.
-- So the theorem about the whole of `recognise` can't be used for it.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA29P.OnlyAtMost where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA29P.Recognise
open import CA29P.Right

accepted : Agrees _==_
accepted zero    zero    = refl
accepted zero    (suc n) = refl
accepted (suc m) zero    = refl
accepted (suc m) (suc n) = accepted m n

wrong : Agrees _≤ᵇ_
wrong zero    zero    = refl
wrong zero    (suc n) = refl
wrong (suc m) zero    = refl
wrong (suc m) (suc n) = wrong m n
