{-# OPTIONS --safe --cubical-compatible #-}

-- The caller's draw is in both fields, and the source is said to allow the product.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA22N.SharedArgument where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA20L.Controls using (size)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Split using (split)
open import CA22N.Bridge
open import CA22N.Queries
open import CA22N.Controls

accepted : verdict beside ≡ true
accepted = refl

refused : verdict captured ≡ true
refused = refl
