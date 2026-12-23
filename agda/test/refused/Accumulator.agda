{-# OPTIONS --safe --cubical-compatible #-}

-- A recursion that changes its other argument. The generator alone accepts it.
-- expect: GenericDocError
-- because: clause 2 of count, `count (suc n) m`, is not in the source language: its recursive call
module Accumulator where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

count : Nat → Nat → Nat
count zero    m = m
count (suc n) m = count n (suc m)

unquoteDecl aᴸ = liftFun Γ₂ (quote count) aᴸ
unquoteDecl bᴸ bᴱ R = certify links (quote count) bᴸ bᴱ R
