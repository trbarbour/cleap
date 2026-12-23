{-# OPTIONS --safe --cubical-compatible #-}

-- A copy moved under a binder is still recognised.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CopyUnderBinder where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

bad : Nat → Nat
bad n = let x = upTo n in x + (bind y ⇐ 1 inn (y + x))

unquoteDecl badᴸ = liftFun refuse-copies Γ₂ (quote bad) badᴸ
