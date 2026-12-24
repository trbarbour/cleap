{-# OPTIONS --erased-cubical --erasure #-}
-- Proved: false.
module MainI6990 where

open import Print
open import I6990Proof using (module Answer; answer)

main : IO ⊤
main = print (Answer.value answer)
