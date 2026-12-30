{-# OPTIONS --safe --cubical-compatible #-}

-- A page of one row that passes without a unit for the look-ahead
-- expect: UnequalTerms
-- because: ran-out != finished nothing 0 of type
module CA35O.FreeLookAhead where

open import Kics.Base
open import CA29O.Controls using (want ; of-search)
open import CA35O.Meter

accepted : metered 3 (want 5 0 1) (of-search 5 0 1) ≡ finished nothing 0
accepted = refl

refused′ : metered 2 (want 5 0 1) (of-search 5 0 1) ≡ finished nothing 0
refused′ = refl
