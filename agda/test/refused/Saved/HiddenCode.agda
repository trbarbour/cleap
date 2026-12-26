{-# OPTIONS --safe --cubical-compatible #-}

-- The print of a program that reaches an opaque function. The macro can't see its code, and
-- says so. It doesn't take a print without it.
-- expect: GenericDocError
-- because: can't be seen
module Saved.HiddenCode where

open import Kics.Base
open import Saved.Print

seen : Nat → Nat
seen n = suc n

opaque
  hidden : Nat → Nat
  hidden n = suc n

through : Nat → Nat
through n = hidden n

accepted : Print seen seen
accepted = print-it

refused : Print seen through
refused = print-it
