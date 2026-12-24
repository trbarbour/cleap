{-# OPTIONS --erased-cubical --erasure --guardedness #-}
-- table: search.txt
module MainSearchWithEvidence where
open import Interact
open import SearchWithEvidence
main : IO ⊤
main = interact program
