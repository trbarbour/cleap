{-# OPTIONS --safe --erased-cubical --erasure #-}
module From8974HComp where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Consequence
import I8974HComp

flag-is-false : flag ≡ false
flag-is-false = anything I8974HComp.impossible
