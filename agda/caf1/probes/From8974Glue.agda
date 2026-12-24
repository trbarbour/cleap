{-# OPTIONS --safe --erased-cubical --erasure #-}
module From8974Glue where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Consequence
import I8974Glue

flag-is-false : flag ≡ false
flag-is-false = anything I8974Glue.impossible
