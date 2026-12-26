{-# OPTIONS --safe --cubical-compatible #-}

-- The print of a program with a part that Agda hasn't found when the macro runs. The macro
-- says so. A print without that part would stay the same when it changes.
-- expect: GenericDocError
-- because: isn't solved yet
module Saved.NotSolved where

open import Kics.Base
open import Saved.Print

first-of : Nat → Nat → Nat
first-of m _ = m

given left-open : Nat → Nat
given n     = first-of n 3
left-open n = first-of n _

accepted : Print given given
accepted = print-it

refused : Print given left-open
refused = print-it
