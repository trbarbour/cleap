{-# OPTIONS --safe --cubical-compatible #-}

-- A data type with a parameter.
-- expect: GenericDocError
-- because: not a data type without parameters
module Parameters where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples
open import Link.Certify

data Box (A : Set) : Set where
  box : A → Box A

unquoteDecl data Boxᴸ constructor boxᴸ choiceᴮ failᴮ =
  liftData (typesOf links) (quote Box) Boxᴸ (boxᴸ ∷ []) choiceᴮ failᴮ
