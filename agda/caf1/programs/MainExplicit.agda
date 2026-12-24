{-# OPTIONS --erased-cubical --erasure #-}
-- Proved: false.
module MainExplicit where

open import Print
open import Explicit using (module Answer; answer)

main : IO ⊤
main = print (Answer.value answer)
