{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- The mode that compiles allows `ua` only where it is erased.
-- refused: DefinitionIsErased
module CompileUnivalence where

open import Cubical.Foundations.Prelude
open import Univalence.Selection
open import Agda.Builtin.Nat using (Nat)

run-time : Selector Nat Index
run-time = transported Nat
