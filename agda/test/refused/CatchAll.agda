{-# OPTIONS --safe --cubical-compatible #-}

-- A clause that overlaps another one.
-- expect: GenericDocError
-- because: a catch-all clause
module CatchAll where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

zeroOrNot : Nat → Nat
zeroOrNot zero = 1
zeroOrNot _    = 0

unquoteDecl zeroOrNotᴸ = liftFun Γ₂ (quote zeroOrNot) zeroOrNotᴸ
