{-# OPTIONS --safe --erased-cubical --erasure #-}
-- What an erased contradiction gives a program that runs: a proof, present at run time, of a false statement about it.
module Consequence where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Prelude using (Empty)

anything : {A : Set} → @0 Empty → A
anything ()

flag : Bool
flag = true
