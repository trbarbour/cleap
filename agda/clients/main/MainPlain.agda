{-# OPTIONS --cubical-compatible #-}
module MainPlain where
open import Interact
open import Plain
main : IO ⊤
main = interact program
