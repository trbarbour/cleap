{-# OPTIONS --safe --cubical-compatible #-}

-- The same on the source side.
-- expect: GenericDocError
-- because: oneᴱ is not what is generated for twice
module WrongMeaning where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

caller : Nat
caller = twice 1

forged : Registry
forged = registry (Registry.types R-upTo) (fun-link (quote twice) (quote twiceᴸ) (quote oneᴱ) refuse-copies ∷ [])

unquoteDecl aᴸ aᴱ R = certify forged (quote caller) aᴸ aᴱ R
