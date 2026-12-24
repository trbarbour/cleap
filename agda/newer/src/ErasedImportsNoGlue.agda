{-# OPTIONS --safe --cubical=erased --erasure --guardedness #-}

-- Unlike a full Cubical module, one without Glue can be used at run time from here.
module ErasedImportsNoGlue where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Interface.Choice
open import NoGluePart

still : Side → Side
still = along (λ _ → Side)
