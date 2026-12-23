{-# OPTIONS --safe --cubical-compatible #-}

-- A program with one constructor less. No name is wrong here.
-- expect: GenericDocError
-- because: changedᴸ is not what is generated for twice
module ChangedBody where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

open import Link.Faults using () renaming (wrongTwiceᴸ to changedᴸ)

caller : Nat
caller = twice 1

forged : Registry
forged = registry (Registry.types R-upTo) (fun-link (quote twice) (quote changedᴸ) (quote twiceᴱ) refuse-copies ∷ [])

unquoteDecl aᴸ aᴱ R = certify forged (quote caller) aᴸ aᴱ R
