{-# OPTIONS --safe --cubical-compatible #-}

-- The block has a solution, but not every row is one.
-- expect: UnequalTerms
-- because: 8 != 4 of type Nat
module CA23F.SomeIsAll where

open import Kics.Base
open import Kics.Runtime using (search ; status ; exhausted ; answers)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; xyz)
open import CA23F.Interval
open import CA23F.Truth using (final)
open import CA23F.Controls

accepted : most (interval 3 xyz 0 [] always) ≡ final 3 xyz [] always
accepted = refl

refused : most (interval 3 xyz 0 [] both-equal) ≡ final 3 xyz [] both-equal
refused = refl
