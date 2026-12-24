{-# OPTIONS --safe --cubical #-}
-- Agda issue 9031, first false step (the example of pull request 9033): a Glue type is as small as its partial types,
-- however large its base is. Where the partial types are nowhere, it is a small copy of the base.
module GlueSmall where

open import Prelude
open import Agda.Builtin.Cubical.Glue using (primGlue; _≃_)

U : Set
U = primGlue Set {φ = i0} (λ _ → Empty) (isOneEmpty {A = λ _ → Empty ≃ Set})
