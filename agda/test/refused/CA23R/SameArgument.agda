{-# OPTIONS --safe --cubical-compatible #-}

-- The caller passes one draw to both open arguments, and claims two.
-- expect: UnequalTerms
-- because: [] != true ∷ [] of type List Bool
module CA23R.SameArgument where

open import Kics.Base
open import Kics.Types hiding (pair)
open import CA21N.Certified using (wideᵗ)
open import CA22N.Queries
open import CA23R.Routes
open import CA23R.Queries

accepted : (p : Nat) → States _ (apart-value p)
accepted p = states-right (wideᵗ own-supply) 2 regions apart-known ((tt , first-draw p) , second-draw p) owned (apart-holds p) (foreign own-supply refl)

refused : (p : Nat) → States _ (same-value p)
refused p = states-right (wideᵗ own-supply) 2 regions apart-known ((tt , first-draw p) , first-draw p) owned (apart-holds p) (foreign own-supply refl)
