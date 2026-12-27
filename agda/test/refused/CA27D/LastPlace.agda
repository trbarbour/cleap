{-# OPTIONS --safe --cubical-compatible #-}

-- The index keeps the first position of a key, and a later one doesn't replace it.
-- expect: UnequalTerms
-- because: inl tt != inr p₁ of type
module CA27D.LastPlace where

open import Kics.Base
open import CA11C.Compressed using (at)
open import CA20C.Controls using (x)
open import CA27D.Controls
open import CA27D.Index

accepted : first-of (at (index 3 [] xyx) x) ≡ just p₀
accepted = refl

refused : first-of (at (index 3 [] xyx) x) ≡ just p₂
refused = refl
