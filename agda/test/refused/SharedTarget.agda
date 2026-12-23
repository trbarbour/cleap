{-# OPTIONS --safe --cubical-compatible #-}

-- Two declarations of one meaning, given the same program.
-- expect: GenericDocError
-- because: twiceᴸ is recorded for two declarations
module SharedTarget where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

again : Nat → Nat
again zero    = 0
again (suc n) = suc (suc (again n))

caller : Nat
caller = again 1

forged : Registry
forged = registry (Registry.types links) (fun-link (quote again) (quote twiceᴸ) (quote twiceᴱ) refuse-copies ∷ Registry.functions links)

unquoteDecl aᴸ aᴱ R = certify forged (quote caller) aᴸ aᴱ R
