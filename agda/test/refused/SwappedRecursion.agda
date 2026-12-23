{-# OPTIONS --safe --cubical-compatible #-}

-- The right variables in the wrong places. The types would not tell.
-- expect: GenericDocError
-- because: clause 2 of swap, `swap (suc n) m`, is not in the source language: its recursive call
module SwappedRecursion where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

swap : Nat → Nat → Nat
swap zero    m = m
swap (suc n) m = suc (swap m n)

unquoteDecl aᴸ aᴱ R = certify links (quote swap) aᴸ aᴱ R
