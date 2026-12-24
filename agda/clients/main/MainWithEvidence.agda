{-# OPTIONS --erased-cubical --erasure --guardedness #-}
module MainWithEvidence where
open import Interact
open import WithEvidence
main : IO ⊤
main = interact program
