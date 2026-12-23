{-# OPTIONS --safe --cubical-compatible #-}

-- A copy that brings a binder of its own (doc/REVIEW-CA0-CA1.md, section 1). The
-- operands are in this order because Agda would contract the binders otherwise.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CopyWithBinder where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

bad : Nat
bad = let x = upTo (bind y ⇐ 0 inn (y + 1)) in x + (bind z ⇐ 0 inn (z + x))

unquoteDecl badᴸ = liftFun Γ₂ (quote bad) badᴸ
