{-# OPTIONS --safe --cubical-compatible #-}

-- One coin worth 2 leaves 1 of 3 to pay in ones. Two are too many: 3 - 4 is 0 for the machine, and no solution.
-- expect: UnequalTerms
-- because: (2 CA13D.Arithmetic.* 2) Kics.Runtime.≤ 3
module CA13D.PastTheTarget where

open import Kics.Base
open import CA13D.Arithmetic using (_-_)
open import CA13D.Draws using (Solves)
open import CA13D.Threshold

accepted : Solves 1 3 5 5 (3 - 2) 1
accepted = solution 1 3 5 5 1 (tt , tt , tt)

refused : Solves 1 3 5 5 (3 - 4) 2
refused = solution 1 3 5 5 2 (tt , tt , tt)
