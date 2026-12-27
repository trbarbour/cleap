{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N: the keys that were found with some fuel are used with less.
-- expect: UnequalTerms
-- because: 9 != 1
module CA30N.OtherFuel where

open import Kics.Base
open import CA27M.Controls using (second)
open import CA30N.Controls using (keys-of-second)
open import CA30N.Session

accepted : Known-keys 9 [] second
accepted = keys-of-second

refused : Known-keys 1 [] second
refused = keys-of-second
