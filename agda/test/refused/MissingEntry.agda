{-# OPTIONS --safe --cubical-compatible #-}

-- A call of something that was not certified.
-- expect: GenericDocError
-- because: it uses twice, which has no entry in the registry
module MissingEntry where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

unquoteDecl aᴸ aᴱ R = certify R-upTo (quote doubleRec) aᴸ aᴱ R
