{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35Q: a preset in place of the guard, for "if x is 2, y isn't 2". It takes the row x = y = 1.
-- expect: UnequalTerms
-- because: [] !=
module CA35Q.PresetForGuard where

open import Kics.Base
open import Kics.Runtime
open import CA28O.Way using (all-on)
open import CA35Q.Compare

accepted : by-preset 9 all-on [] 2 2 2 3 0 9 ≡ by-the-guard 9 all-on [] 2 2 2 3 0 9
accepted = refl

refused : by-preset 9 all-on [] 2 2 2 4 0 9 ≡ by-the-guard 9 all-on [] 2 2 2 4 0 9
refused = refl
