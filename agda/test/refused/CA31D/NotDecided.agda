{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D: two families of four blocks have the same number for each block, each pair and
-- each triple. One shows 7 tuples and the other one 8. So with all of them solved the upper
-- limit for the first one is still 8.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA31D.NotDecided where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31D.Two using (module Blocks)

accepted : highest (Blocks.tighter 10 odd-sum) ≡ 8
accepted = refl

refused : highest (Blocks.tighter 10 even-sum) ≡ 7
refused = refl
