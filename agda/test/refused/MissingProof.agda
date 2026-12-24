{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- Without the proof the checked use is refused, though the operation alone still
-- type-checks here and runs in clients/Plain.agda.
-- expect: CoverageIssue
-- because: refused s .proof
module MissingProof where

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

operation : Side → Code
operation = Verified.convert straight-verified

refused : (s : Side) → Checked s
refused s .code = operation s
