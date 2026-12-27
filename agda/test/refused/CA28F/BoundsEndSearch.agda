{-# OPTIONS --safe --cubical-compatible #-}

-- Two equal numbers don't end the search. The status is that of its own fuel.
-- expect: UnequalTerms
-- because: cut != exhausted of type Kics.Runtime.Status
module CA28F.BoundsEndSearch where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA20C.Controls using (xyz)
open import CA23F.Interval using (_to_ ; report)
open import CA28F.Inspect
open import CA28F.Controls

accepted : reported 3 xyz leftmost 1 0 [] hopeless ≡ report (0 to 0) cut
accepted = refl

refused : reported 3 xyz leftmost 1 0 [] hopeless ≡ report (0 to 0) exhausted
refused = refl
