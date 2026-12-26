{-# OPTIONS --safe --cubical-compatible #-}

-- A check that stopped at one number, continued as the check of another.
-- expect: UnequalTerms
-- because: 5 !=< 6 of type Nat
module CA21D.OtherPause where

open import Kics.Base
open import CA12A.Controls using (deep)
open import CA21D.Checking

stopped : Checked 1 deep 5
stopped = continue 2 (start 1 deep 5)

accepted : Checked 1 deep 5
accepted = continue 3 stopped

refused : Checked 1 deep 6
refused = continue 3 stopped
