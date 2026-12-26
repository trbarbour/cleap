{-# OPTIONS --safe --cubical-compatible #-}

-- The request also names z, so each answer counts two assignments.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA23F.AnswersAsWinners where

open import Kics.Base
open import Kics.Runtime using (search ; status ; exhausted ; answers)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; xyz)
open import CA23F.Interval
open import CA23F.Truth using (final)
open import CA23F.Controls

accepted : least (interval 2 xy 2 [] both-equal) ≡ size (answers (search 2 [] (tree both-equal)))
accepted = refl

refused : least (interval 3 xyz 2 [] both-equal) ≡ size (answers (search 2 [] (tree both-equal)))
refused = refl
