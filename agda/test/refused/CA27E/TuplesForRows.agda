{-# OPTIONS --safe --cubical-compatible #-}

-- The number of different tuples isn't the number of rows of one tuple. They are equal by chance if as many free names are
-- hidden as selected.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA27E.TuplesForRows where

open import Kics.Base
open import CA13H.Language using (_≐_)
open import CA15C.Finite using (size)
open import CA24K.Classes using (free-classes ; power)
open import CA24K.Controls using (b ; c)
open import CA27E.Controls
open import CA27E.Extend

accepted : size (rows-with 3 1 only-a (b ≐ c ∷ []) (one true)) ≡ power (free-classes 3 1 only-a (b ≐ c ∷ []))
accepted = refl

refused : size (rows-with 3 1 only-a [] (one true)) ≡ power (free-classes 3 1 only-a [])
refused = refl
