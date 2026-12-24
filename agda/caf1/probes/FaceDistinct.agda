{-# OPTIONS --safe --cubical #-}
-- Control for issue 9032: the ordinary cases of `primFaceForall`. All versions agree on them.
module FaceDistinct where

open import Prelude
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)

-- The two interval terms are one term for the checker.
record Same (x y : I) : Set₁ where
  field along : (P : I → Set) → P x → P y

same : {x : I} → Same x x
same .Same.along _ p = p

distinct : (x y : I) → Same (primFaceForall (λ i → i ∨ (x ∧ ~ y))) (x ∧ ~ y)
distinct x y = same

bound : Same (primFaceForall (λ i → i ∨ ~ i)) i0
bound = same

unused : (x : I) → Same (primFaceForall (λ i → x)) x
unused x = same
