{-# OPTIONS --erased-cubical --erasure #-}

module MainFalse where

open import Agda.Builtin.Bool
open import Print

main : IO ⊤
main = print false
