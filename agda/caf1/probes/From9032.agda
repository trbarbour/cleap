{-# OPTIONS --safe --erased-cubical --erasure #-}
module From9032 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Consequence
import I9032

flag-is-false : flag ≡ false
flag-is-false = anything I9032.impossible
