{-# OPTIONS --safe --cubical-compatible #-}

-- An entry written by hand, with a program of the right type and another meaning.
-- expect: GenericDocError
-- because: oneᴸ is not what is generated for twice
module WrongTarget where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

caller : Nat
caller = twice 1

forged : Registry
forged = registry (Registry.types R-upTo) (fun-link (quote twice) (quote oneᴸ) (quote twiceᴱ) refuse-copies ∷ [])

unquoteDecl aᴸ aᴱ R = certify forged (quote caller) aᴸ aᴱ R
