{-# OPTIONS --safe --cubical-compatible #-}

-- A clause that overlaps another one.
-- expect: GenericDocError
-- because: a catch-all clause
module CatchAll where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

isZero : Nat → Nat
isZero zero = 1
isZero _    = 0

unquoteDecl isZeroᴸ = liftFun refuse-copies Γ₂ (quote isZero) isZeroᴸ
