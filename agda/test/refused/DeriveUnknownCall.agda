{-# OPTIONS --safe --cubical-compatible #-}

-- A derivation for a program that calls a function without a certificate.
-- expect: GenericDocError
-- because: +ᴱ is called, and no certificate for it is given
module DeriveUnknownCall where

open import Kics.Base
open import Kics.Examples hiding (one)
open import Link.Places
open import Link.Derive

row : TranslatesFor links double
row = derive [] links double
