{-# OPTIONS --safe --cubical-compatible #-}

-- The source language does not take pairs apart. The generator alone accepts it.
-- expect: GenericDocError
-- because: clause 1 of first, `first (pair a b)`, is not in the source language: it matches on pair
module MatchOnPair where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

first : Pair → Nat
first (pair a b) = a

unquoteDecl aᴸ = liftFun Γ₂ (quote first) aᴸ
unquoteDecl bᴸ bᴱ R = certify links (quote first) bᴸ bᴱ R
