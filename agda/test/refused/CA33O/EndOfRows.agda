{-# OPTIONS --safe --cubical-compatible #-}

-- The end of the rows under a fuel that cuts the search, offered as the end of the search.
-- expect: UnequalTerms
-- because: none-yet != none-ever of type Standing
module CA33O.EndOfRows where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive
open import CA33O.Controls

over : Nat → Set
over fuel = where-it-is (from doubling always-honest fuel 0 9) ≡ just none-ever

accepted : over 6
accepted = refl

refused′ : over 5
refused′ = refl
