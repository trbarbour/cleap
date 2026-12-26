{-# OPTIONS --safe --cubical-compatible #-}

-- With one unit the block has two stopped prefixes, and one of them can't win.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA23F.OnePerPrefix where

open import Kics.Base
open import Kics.Runtime using (search ; status ; exhausted ; answers)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; xyz)
open import CA23F.Interval
open import CA23F.Truth using (final)
open import CA23F.Controls

accepted : one-per-prefix 0 both-true ≡ final 2 xy [] both-true
accepted = refl

refused : one-per-prefix 1 both-true ≡ final 2 xy [] both-true
refused = refl
