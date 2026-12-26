{-# OPTIONS --safe --cubical-compatible #-}

-- All assignments are known to win, and still the search was cut.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA24J.ClosedAsDone where

open import Kics.Base
open import Kics.Runtime using (Status ; search ; status ; cut ; exhausted)
open import CA19B.Plan using (tree)
open import CA24J.Count
open import CA24J.Controls

accepted : interval 5 five 3 [] wide ≡ 32 to 32
accepted = refl

refused : status (search 3 [] (tree wide)) ≡ exhausted
refused = refl
