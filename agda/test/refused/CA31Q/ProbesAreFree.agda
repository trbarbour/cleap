{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q: probes that find nothing are said to cost nothing.
-- expect: UnequalTerms
-- because: 12 != 0
module CA31Q.ProbesAreFree where

open import Kics.Base
open import CA31C.Controls using (opposite)
open import CA31Q.Controls using (work; work-of)

neighbour : (work-of 0 (opposite 1) ≡ work 0 0 4 4) × (work-of 9 (opposite 1) ≡ work 0 12 4 4)
neighbour = refl , refl

claim : work-of 9 (opposite 1) ≡ work 0 0 4 4
claim = refl
