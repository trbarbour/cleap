{-# OPTIONS --safe --cubical-compatible #-}

-- The quotient gives the last coin that its own share of the budget allows. At a budget of 180 that is the end of the span;
-- at 90 the two units for x and y, which aren't 0, take two coins away.
-- expect: UnequalTerms
-- because: 28 != 30 of type Nat
module CA13D.DivisionAlone where

open import Kics.Base
open import CA13D.Threshold

accepted : affordable 0 120 120 60 180 ≡ upto 0 (reach 0 120 120 60 180)
accepted = refl

refused : affordable 0 120 120 60 90 ≡ upto 0 (reach 0 120 120 60 90)
refused = refl
