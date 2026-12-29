{-# OPTIONS --safe --cubical-compatible #-}

-- The lower limit of the added terms, taken for the sum of their lower limits. For the upper limits that is right.
-- expect: UnequalTerms
-- because: 0 != 1
module CA33G.LowerIsNotAdditive where

open import Kics.Base
open import CA33G.Controls
open import CA33G.Sum

accepted : upper-limit by-first no-edges apart ≡ upper-by-terms by-first no-edges apart
accepted = refl

refused : lower-limit by-first no-edges apart ≡ lower-by-terms by-first no-edges apart
refused = refl
