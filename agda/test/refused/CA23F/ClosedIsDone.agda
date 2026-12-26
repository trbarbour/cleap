{-# OPTIONS --safe --cubical-compatible #-}

-- Both numbers are 0, and the search is cut all the same.
-- expect: UnequalTerms
-- because: Kics.Runtime.cut != exhausted of type Kics.Runtime.Status
module CA23F.ClosedIsDone where

open import Kics.Base
open import Kics.Runtime using (search ; status ; exhausted ; answers)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; xyz)
open import CA23F.Interval
open import CA23F.Truth using (final)
open import CA23F.Controls

accepted : interval 3 xyz 0 [] never ≡ (0 to 0)
accepted = refl

refused : state (reported 3 xyz 0 [] never) ≡ exhausted
refused = refl
