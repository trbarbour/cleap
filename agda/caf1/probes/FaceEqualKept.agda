{-# OPTIONS --safe --cubical #-}
-- Issue 9032, the corrected step: the same as putting x for y in `FaceDistinct.distinct`.
module FaceEqualKept where

open import Prelude
open import FaceDistinct using (Same; same)
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)

equal : (x : I) → Same (primFaceForall (λ i → i ∨ (x ∧ ~ x))) (x ∧ ~ x)
equal x = same
