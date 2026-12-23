{-# OPTIONS --safe --cubical-compatible #-}

-- One declaration, two entries.
-- expect: GenericDocError
-- because: twice already has an entry in the registry
module SecondEntry where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

unquoteDecl aᴸ aᴱ R = certify links (quote twice) aᴸ aᴱ R
