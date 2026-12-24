{-# OPTIONS --safe --erased-cubical --erasure #-}
module From9031 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Consequence
import I9031

flag-is-false : flag ≡ false
flag-is-false = anything I9031.impossible
