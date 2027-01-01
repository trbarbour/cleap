{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L: a ledger that says it in one cell only isn't one of those that the theorems are about.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA37L.OneSided where

open import Kics.Base
open import CA30R.Ledger using (fresh)
open import CA37L.Controls
open import CA37L.Paths using (Both-ways)

accepted : Both-ways (fresh {2} ((tt , 2) , 2))
accepted (inl _)       (inl _)       = refl
accepted (inl _)       (inr (inl _)) = refl
accepted (inr (inl _)) (inl _)       = refl
accepted (inr (inl _)) (inr (inl _)) = refl

refused : Both-ways one-sided
refused (inl _)       (inl _)       = refl
refused (inl _)       (inr (inl _)) = refl
refused (inr (inl _)) (inl _)       = refl
refused (inr (inl _)) (inr (inl _)) = refl
