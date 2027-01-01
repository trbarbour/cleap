{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38F: the book of CA37F's chain is empty, and that is taken to say that no tuple is in all five. One is.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA38F.EmptyIsNone where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA37F.Controls using (chain ; all-five)
open import CA38F.Controls using (from ; all-pairs ; all-triples)

neighbour : size (from (chain false) (all-pairs ++ all-triples) 100 (1 ∷ 2 ∷ [])) ≡ 0
neighbour = refl

refused : all-five (chain false) ≡ 0
refused = refl
