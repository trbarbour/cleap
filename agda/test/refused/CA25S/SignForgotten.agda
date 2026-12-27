{-# OPTIONS --safe --cubical-compatible #-}

-- The caller says that z is x turned round. A clause on z needs its sign turned, too.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA25S.SignForgotten where

open import Kics.Base
open import CA23I.Controls using (chosen)
open import CA25S.Controls

accepted : wrongly unturned equal (chosen together) ≡ at-fuel 1 equal (chosen together)
accepted = refl

refused : wrongly unturned turned (chosen together) ≡ at-fuel 1 turned (chosen together)
refused = refl
