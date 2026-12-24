{-# OPTIONS --cubical-compatible #-}
-- table: search.txt
module MainSearchPlain where
open import Interact
open import SearchPlain
main : IO ⊤
main = interact program
