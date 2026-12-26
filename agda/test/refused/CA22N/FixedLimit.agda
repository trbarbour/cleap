{-# OPTIONS --safe --cubical-compatible #-}

-- Every second number gets the whole limit, and the result is taken for the search of the pair.
-- expect: UnequalTerms
-- because: exhausted != cut of type Status
module CA22N.FixedLimit where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA20L.Controls using (size)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Split using (split)
open import CA22N.Bridge
open import CA22N.Queries
open import CA22N.Controls

accepted : status (client loose 1 2) ≡ status (ordinary loose 1 2)
accepted = refl

refused : status (fixed-limit loose 1 2) ≡ status (ordinary loose 1 2)
refused = refl
