{-# OPTIONS --safe --cubical-compatible #-}

-- 5 is impossible, so nothing is returned at fuel 3 or at 4. Only at 4 has the search ended.
-- expect: UnequalTerms
-- because: cut != exhausted of type Kics.Runtime.Status
module CA14D.EmptyIsNotEnded where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA14D.Model

accepted : reference 5 2 2 4 ≡ outcome [] exhausted
accepted = refl

refused : reference 5 2 2 3 ≡ outcome [] exhausted
refused = refl
