{-# OPTIONS --cubical=no-glue #-}

-- The plain client in the mode without Glue.
module MainNoGlue where

open import Interact
open import Plain

main : IO ⊤
main = interact program
