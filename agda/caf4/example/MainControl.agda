{-# OPTIONS --erased-cubical --erasure #-}

module MainControl where

open import Swap using (module False)
open import Control using (answer)
open import Print

main : IO ⊤
main = print (False.value answer)
