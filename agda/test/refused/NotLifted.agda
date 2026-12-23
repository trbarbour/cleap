{-# OPTIONS --safe --cubical-compatible #-}

-- A call to a function that has no lifted definition.
-- expect: GenericDocError
-- because: no lifted definition is given
module NotLifted where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples
open import Link.Certify

triple : Nat → Nat
triple n = double n + n

unquoteDecl tripleᴸ = liftFun (envOf R-twice) (quote triple) tripleᴸ
