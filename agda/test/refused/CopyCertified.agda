{-# OPTIONS --safe --cubical-compatible #-}

-- The certified entry point always checks for copies.
-- expect: GenericDocError
-- because: a call that can choose occurs more than once
module CopyCertified where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

copied : Nat
copied = let x = coin in x + x

unquoteDecl aᴸ aᴱ R = certify links (quote copied) aᴸ aᴱ R
