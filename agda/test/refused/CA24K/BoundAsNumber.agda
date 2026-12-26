{-# OPTIONS --safe --cubical-compatible #-}

-- The bound isn't the number of tuples of every program, also when the search is done.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA24K.BoundAsNumber where

open import Kics.Base
open import CA21J.Controls using (seen-x ; common-x ; just-x ; shared)
open import CA24K.Controls

accepted : shown-now 9 (just-x , seen-x) [] shared ≡ bound (just-x , seen-x) []
accepted = refl

refused : shown-now 9 (just-x , common-x) [] shared ≡ bound (just-x , common-x) []
refused = refl
