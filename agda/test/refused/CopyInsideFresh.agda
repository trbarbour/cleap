{-# OPTIONS --safe --cubical-compatible #-}

-- Nor for a copy inside the marked call.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CopyInsideFresh where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

bad : Nat
bad = let x = coin in double x + fresh (double x)

unquoteDecl badᴸ = liftFun Γ₂ (quote bad) badᴸ
