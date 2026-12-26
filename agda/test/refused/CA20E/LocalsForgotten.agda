{-# OPTIONS --safe --cubical-compatible #-}

-- The rows without the local bits are not the completions: each stands for as many as its alternative leaves open.
-- expect: UnequalTerms
-- because: 10 != 4 of type Nat
module CA20E.LocalsForgotten where

open import Kics.Base

open import CA20E.Controls

accepted : at-fuel 1 [] widths ≡ 10
accepted = refl

refused : at-fuel 1 [] widths ≡ left [] widths
refused = refl
