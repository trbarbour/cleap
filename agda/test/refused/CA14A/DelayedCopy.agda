{-# OPTIONS --safe --cubical-compatible #-}

-- A second 7 still waits. That 7 is in the list already is no evidence.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA14A.DelayedCopy where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable
open import CA14A.Controls

accepted : Harmless (Left 1 [] ended)
accepted = tt

refused : found (resume 0 (layers 1 (start [] twin))) ≡ found (layers 1 (start [] twin))
refused = refl
