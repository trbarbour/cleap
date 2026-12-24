{-# OPTIONS --erased-cubical --erasure #-}

module Main where

open import Swap using (module False)
open import Flipped using (answer)
open import Print

main : IO ⊤
main = print (False.value answer)
