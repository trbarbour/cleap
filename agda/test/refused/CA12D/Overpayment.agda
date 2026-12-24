{-# OPTIONS --safe --cubical-compatible #-}

-- Two coins of two units don't pay 3. A test by a truncated difference would accept them.
-- expect: UnequalTerms
-- because: 4 != 3
module CA12D.Overpayment where

open import Kics.Base
open import CA12D.Interval
open import CA12D.Controls using (lenient)

passes : lenient 3 0 2 ≡ true
passes = refl

accepted : Solution 4 0 2 (0 , 2)
accepted = tt , tt , refl

refused : Solution 3 0 2 (0 , 2)
refused = tt , tt , refl
