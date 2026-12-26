{-# OPTIONS --safe --cubical-compatible #-}

-- No row of the block can win, and both numbers are 0. The search was stopped all the same.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA22I.StatusFromBounds where

open import Kics.Base
open import Kics.Runtime using (Status ; cut ; exhausted ; search ; status)
open import CA19B.Plan using (tree)
open import CA22I.Controls

accepted : status (search 2 [] (tree impossible)) ≡ exhausted
accepted = refl

refused : status (search 0 [] (tree impossible)) ≡ exhausted
refused = refl
