{-# OPTIONS --safe --cubical-compatible #-}

-- A binding that fails has no effect until it is read.
-- expect: UnequalTerms
-- because: [] != (0 , 2) ∷ []
module CA13F.FailureRead where

open import Kics.Base
open import CA13F.Look
open import CA13F.Requests
open import CA13F.Binders

accepted : account (programFor binder-links ignoring) 2 1 0 0 ≡ ((0 , 2) ∷ [] , true)
accepted = refl

refused : account (programFor binder-links asking) 2 1 0 0 ≡ ((0 , 2) ∷ [] , true)
refused = refl
