{-# OPTIONS --safe --cubical-compatible #-}

-- A function as an argument.
-- expect: GenericDocError
-- because: only first-order types
module HigherOrder where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

apply : (Nat → Nat) → Nat
apply f = f 1

unquoteDecl applyᴸ = liftFun refuse-copies Γ₂ (quote apply) applyᴸ
