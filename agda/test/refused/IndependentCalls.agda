{-# OPTIONS --safe --cubical-compatible #-}

-- Two evaluations for the predecessor. The source language has one result.
-- expect: GenericDocError
-- because: clause 2 of independent, `independent (suc n)`, is not in the source language: it calls itself more than once
module IndependentCalls where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

independent : Nat → Nat
independent zero    = coin
independent (suc n) = independent n + fresh (independent n)

unquoteDecl aᴸ aᴱ R = certify links (quote independent) aᴸ aᴱ R
