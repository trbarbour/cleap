{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S: the last solution has a 0, which saves one unit. The formula for the points
-- between the ends would give 5 there.
-- expect: UnequalTerms
-- because: 4 != 5
module CA26S.LinearEnds where

open import Kics.Base
open import CA24G.Price using (price)
open import CA26S.Line using (point)

accepted : price 3 3 (point 3 1 2 1 1) ≡ 4
accepted = refl

wrong : price 3 3 (point 3 1 2 1 1) ≡ 5
wrong = refl
