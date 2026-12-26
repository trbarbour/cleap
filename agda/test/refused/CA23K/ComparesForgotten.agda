{-# OPTIONS --safe --cubical-compatible #-}

-- The fifth comparison is one too many, and the test goes on.
-- expect: UnequalTerms
-- because: no-compares 90 != common (key true 1) 90 0 of type Finding
module CA23K.ComparesForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA23K.Bounded
open import CA23K.Controls using (one ; two)
open import CA23K.Inspect
open import CA23K.Shapes

accepted : inspect 100 5 one (late 2) ≡ no-compares 90
accepted = refl

refused : inspect 100 5 one (late 2) ≡ common (key true 1) 90 0
refused = refl
