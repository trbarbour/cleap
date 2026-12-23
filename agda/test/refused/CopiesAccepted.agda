{-# OPTIONS --safe --cubical-compatible #-}

-- An entry made without the check on copies.
-- expect: GenericDocError
-- because: twiceᴸ was generated without the check on copies
module CopiesAccepted where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

caller : Nat
caller = twice 1

forged : Registry
forged = registry (Registry.types R-upTo) (fun-link (quote twice) (quote twiceᴸ) (quote twiceᴱ) accept-copies ∷ [])

unquoteDecl aᴸ aᴱ R = certify forged (quote caller) aᴸ aᴱ R
