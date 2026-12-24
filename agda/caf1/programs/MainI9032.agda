{-# OPTIONS --erased-cubical --erasure #-}
-- Proved: false, from the contradiction of issue 9032.
module MainI9032 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Print
open import Consequence using (flag)
open import From9032 using (flag-is-false)

checked : (b : Bool) → b ≡ false → Bool
checked b _ = b

main : IO ⊤
main = print (checked flag flag-is-false)
