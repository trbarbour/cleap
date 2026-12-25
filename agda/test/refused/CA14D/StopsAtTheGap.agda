{-# OPTIONS --safe --cubical-compatible #-}

-- The payments for 2 at fuel 3 are the two ends. A scan that stops at the payment between them gives one.
-- expect: UnequalTerms
-- because: scan 2 2 2 3 0 3 ≡ answers (reference 2 2 2 3)
module CA14D.StopsAtTheGap where

open import Kics.Base
open import Kics.Runtime using (answers)
open import CA14D.Model
open import CA14D.Controls using (scan)

accepted : scan 2 2 2 4 0 3 ≡ answers (reference 2 2 2 4)
accepted = refl

refused : scan 2 2 2 3 0 3 ≡ answers (reference 2 2 2 3)
refused = refl
