{-# OPTIONS --safe --cubical-compatible #-}

-- The generator can lift this type and the source language has none for it.
-- expect: GenericDocError
-- because: Switch is not in the source language, which has Nat and types with one constructor of two fields
module TypeWithTwo where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify

data Switch : Set where
  on off : Switch

unquoteDecl data Switchᴸ constructor onᴸ offᴸ choiceˢ failˢ =
  liftData (typesOf links) (quote Switch) Switchᴸ (onᴸ ∷ offᴸ ∷ []) choiceˢ failˢ
unquoteDecl observeSwitch R = certifyType links (quote Switch) (quote Switchᴸ) observeSwitch R
