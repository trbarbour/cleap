{-# OPTIONS --erased-cubical --erasure #-}

module MainTrue where

open import Agda.Builtin.Bool
open import Print

main : IO ⊤
main = print true
