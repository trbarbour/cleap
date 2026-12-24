{-# OPTIONS --cubical-compatible #-}
-- table: search.txt
module MainSearchCertified where
open import Interact
open import SearchCertified
main : IO ⊤
main = interact program
