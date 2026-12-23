{-# OPTIONS --safe --cubical-compatible #-}

-- A bound variable is one value; marking a use of it as a new evaluation is a mistake.
-- expect: GenericDocError
-- because: `fresh` on anything but a call
module FreshVariable where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

bad : Nat
bad = bind x ⇐ coin inn (x + fresh x)

unquoteDecl badᴸ = liftFun Γ₂ (quote bad) badᴸ
