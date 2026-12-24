{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- The crossed operation with the theorem about the straight one.
-- expect: UnequalTerms
-- because: straightTo s != crossedTo s
module WrongOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import Univalence.Verified

record Checked (s : Side) : Set where
  field
    code     : Code
    @0 proof : transport (ua (asEquiv straight)) s ≡ code
open Checked

accepted : (s : Side) → Checked s
accepted s .code  = Verified.convert straight-verified s
accepted s .proof = Verified.is-transport straight-verified s

refused : (s : Side) → Checked s
refused s .code  = Verified.convert crossed-verified s
refused s .proof = Verified.is-transport straight-verified s
