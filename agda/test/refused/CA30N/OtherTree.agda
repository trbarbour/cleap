{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N: the keys that were found for one tree are used for another one that has the same
-- keys in the same places.
-- expect: UnequalTerms
-- because: 10 != 20
module CA30N.OtherTree where

open import Kics.Base
open import CA27M.Controls using (second)
open import CA30N.Controls using (changed ; keys-of-second)
open import CA30N.Session

accepted : Known-keys 9 [] second
accepted = keys-of-second

refused : Known-keys 9 [] changed
refused = keys-of-second
