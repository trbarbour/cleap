{-# OPTIONS --safe --cubical-compatible #-}

-- What a search returns, apart from any search: the answers, and whether it was cut.
-- A client reads this. Kics.Runtime, which searches, hands these names on.
module Kics.Outcome where

open import Kics.Base

data Status : Set where
  exhausted cut : Status

record Outcome (A : Set) : Set where
  constructor outcome
  field
    answers : List A
    status  : Status
open Outcome public

-- Defined by recursion rather than as an equation: matching on `cut ≡ exhausted`
-- would not compute under transport in Cubical Agda.
Exhausted : Status → Set
Exhausted exhausted = ⊤
Exhausted cut       = ⊥
