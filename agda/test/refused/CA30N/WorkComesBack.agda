{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N: the visits of a record that is given up are said to be free again, as its places are.
-- expect: UnequalTerms
-- because: 16 != 11
module CA30N.WorkComesBack where

open import Kics.Base
open import CA23R.Routes using (going-on)
open import CA27M.Controls using (second ; in-each-other)
open import CA29M.Tally using (spent)
open import CA30N.Controls using (of)

accepted : spent (of 2 16) ≡ 16
accepted = refl

refused : spent (of 2 16) ≡ 11
refused = refl
