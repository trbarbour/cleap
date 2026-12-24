{-# OPTIONS --safe --cubical #-}
-- For exposure.sh: transport in a Glue type calls `primFaceForall` itself (`doGlueKanOp` in Agda's
-- Primitive/Cubical/Glue.hs), and takes the negation of its result as a face too (`mkGComp`). The false claim at the end is
-- refused; what matters is the term that Agda shows for `moved x y a`. This module names no such primitive.
module GlueTransport where

open import Prelude
open import Univalence using (idEquiv)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue)

-- From the face x ∧ ~ y to everywhere.
moved : {A : Set} (x y : I) → A → A
moved {A} x y a = transp (λ i → primGlue A {φ = i ∨ (x ∧ ~ y)} (λ _ → A) (λ _ → idEquiv A)) i0
                         (prim^glue {φ = x ∧ ~ y} (λ _ → a) a)

claim : {A : Set} (x y : I) (a : A) → moved x y a ≡ a
claim x y a = refl
