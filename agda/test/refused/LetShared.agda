{-# OPTIONS --safe --cubical-compatible #-}

-- The binding of a `let` is lost, so its two uses may not be guessed at.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module LetShared where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

bad : Nat
bad = let x = coin in x + x

unquoteDecl badᴸ = liftFun refuse-copies Γ₂ (quote bad) badᴸ
