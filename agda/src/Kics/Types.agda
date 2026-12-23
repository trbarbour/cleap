{-# OPTIONS --safe --cubical-compatible #-}

-- The types of the examples, and what is GENERATED from them. They are apart from
-- the programs, so that what is proved about lifted values doesn't depend on
-- which programs there are.
module Kics.Types where

open import Kics.Base
open import Kics.Runtime
open import Kics.Lift
open import Link.Certify

data Pair : Set where
  pair : Nat → Nat → Pair

------------------------------------------------------------------------
-- Generated data types and observers

unquoteDecl data Natᴸ constructor zeroᴸ sucᴸ choiceᴺ failᴺ =
  liftData (typesOf empty) (quote Nat) Natᴸ (zeroᴸ ∷ sucᴸ ∷ []) choiceᴺ failᴺ
unquoteDecl observeNat R-Nat = certifyType empty (quote Nat) (quote Natᴸ) observeNat R-Nat

unquoteDecl data Pairᴸ constructor pairᴸ choiceᴾ failᴾ =
  liftData (typesOf R-Nat) (quote Pair) Pairᴸ (pairᴸ ∷ []) choiceᴾ failᴾ
unquoteDecl observePair R-Pair = certifyType R-Nat (quote Pair) (quote Pairᴸ) observePair R-Pair
