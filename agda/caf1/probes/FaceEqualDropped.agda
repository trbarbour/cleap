{-# OPTIONS --safe --cubical #-}
-- Issue 9032, first false step: at one variable the contradictory face x ∧ ~ x is dropped, so the result is i0.
module FaceEqualDropped where

open import Prelude
open import FaceDistinct using (Same; same)
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)

equal : (x : I) → Same (primFaceForall (λ i → i ∨ (x ∧ ~ x))) i0
equal x = same
