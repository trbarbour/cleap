{-# OPTIONS --safe --cubical-compatible #-}

-- Without a success the number is 0, which is right only when nothing is left to do.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12B.EmptyIsNotZero where

open import Kics.Base
open import CA12B.Threshold
open import CA12B.Controls using (root; barren)

accepted : Finishing [] root (by-prices [] root)
accepted = record { finished = λ _ _ → tt ; only = λ _ _ → tt }

refused : Finishing [] barren (by-prices [] barren)
refused = sufficient [] barren (compared→within [] barren tt)
