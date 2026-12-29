{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A: the program at the supply `left []`, claimed to be the tree of the guide's `ask`.
-- That one starts at `left []` itself, which is the program at `[]`.
-- expect: UnequalTerms
-- because: false ∷ [] != []
module CA33A.WrongSupply where

open import Kics.Base
open import Kics.Runtime using (left)
open import Kics.Types using (observePair)
open import CA31A.Stock using (joinedᴸ)
open import CA31A.Same using (guide)
open import CA33A.Linked

accepted : (t b c : Nat) → observePair (program t b c []) ≡ guide joinedᴸ t b c
accepted t b c = refl

refused : (t b c : Nat) → observePair (program t b c (left [])) ≡ guide joinedᴸ t b c
refused t b c = refl
