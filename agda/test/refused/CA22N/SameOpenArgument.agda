{-# OPTIONS --safe --cubical-compatible #-}

-- One open argument for both parameters, and the check is expected to say yes.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA22N.SameOpenArgument where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA20L.Controls using (size)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Split using (split)
open import CA22N.Bridge
open import CA22N.Queries
open import CA22N.Controls

accepted : split 2 wideᴱ apart-known ≡ true
accepted = refl

refused : split 2 wideᴱ same-known ≡ true
refused = refl
