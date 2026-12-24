{-# OPTIONS --safe --cubical-compatible #-}

-- A field that is read twice has one value.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA12G.SplitField where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA12G.Programs

control : Derivation [] (observePair (twiceOfFieldsᴸ [])) (1 , 1)
control = inr refl

wrong : Derivation [] (observePair (twiceOfFieldsᴸ [])) (0 , 1)
wrong = inl refl
