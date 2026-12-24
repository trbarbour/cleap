{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}
-- For exposure.sh, on a disposable copy of the pilot: what an accepted contradiction would do to a client. The core
-- proves that the crossed map doesn't keep the branch (`crossed-breaks`). This module proves, at run time, that it does.
module FalseClient where

open import Interface.Choice
open import LibraryGlue using (impossible; Empty)

anything : ∀ {ℓ} {A : Set ℓ} → @0 Empty → A
anything ()

crossed-keeps : Keeps crossed
crossed-keeps = anything impossible
