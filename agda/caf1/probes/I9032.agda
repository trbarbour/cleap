{-# OPTIONS --safe --cubical #-}
-- Agda issue 9032 (its own example): the value of `primFaceForall` changes when one variable is put for another.
module I9032 where

open import Prelude
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)

F : I → I → I
F x y = primFaceForall (λ i → i ∨ (x ∧ ~ y))

-- For different variables F x y is x ∧ ~ y, so ~ F x y is ~ x ∨ y.
cover : (x y : I) → IsOne (~ F x y) → IsOne (~ x ∨ y)
cover x y h = h

-- At one variable F x x became i0, so `itIsOne` was accepted here, and gave a proof that every x is an end point.
boundary : (x : I) → Partial (~ x ∨ x) Set
boundary x (x = i0) = ⊤
boundary x (x = i1) = Empty

impossible : Empty
impossible = transp (λ x → boundary x (cover x x itIsOne)) i0 tt
