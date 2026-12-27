{-# OPTIONS --safe --cubical-compatible #-}

-- A parent is an earlier block. The first block has none before it, so it can't name one, and no list of parents has a cycle.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA29D.Forward where

open import Kics.Base
open import CA29D.Forest

accepted : Forest 2
accepted = (tt , nothing) , just (inl tt)

refused : Forest 2
refused = (tt , just (inl tt)) , nothing
