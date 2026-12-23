{-# OPTIONS --safe --cubical-compatible #-}

-- `fresh` waives the check for the call it marks, not for one beside it.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CopyBesideFresh where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

bad : Nat
bad = (coin + fresh coin) + (let x = upTo 1 in x + x)

unquoteDecl badᴸ = liftFun Γ₂ (quote bad) badᴸ
