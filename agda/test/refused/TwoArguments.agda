{-# OPTIONS --safe --cubical-compatible #-}

-- The order in which two matched arguments are demanded is not visible.
-- expect: GenericDocError
-- because: more than one argument is matched
module TwoArguments where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

least : Nat → Nat → Nat
least zero    zero    = zero
least zero    (suc n) = zero
least (suc m) zero    = zero
least (suc m) (suc n) = suc (least m n)

unquoteDecl leastᴸ = liftFun refuse-copies Γ₂ (quote least) leastᴸ
