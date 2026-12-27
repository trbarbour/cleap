{-# OPTIONS --safe --cubical-compatible #-}

-- Successes with x true may not be counted with x decided before the search. That makes the draw of x free, and with two units of fuel a block succeeds that the search cuts. With three units both counts agree.
-- expect: UnequalTerms
-- because: 4 != 0 of type Nat
module CA27P.DecidedEarly where

open import Kics.Base
open import CA27P.Controls

accepted : decided-early 3 ≡ said-of-rows 3
accepted = refl

refused : decided-early 2 ≡ said-of-rows 2
refused = refl
