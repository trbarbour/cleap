{-# OPTIONS --safe --cubical-compatible #-}

-- Nested patterns would need a case tree, which reflection does not give.
-- expect: GenericDocError
-- because: a nested or literal pattern
module NestedPattern where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

half : Nat → Nat
half zero          = zero
half (suc zero)    = zero
half (suc (suc n)) = suc (half n)

unquoteDecl halfᴸ = liftFun refuse-copies Γ₂ (quote half) halfᴸ
