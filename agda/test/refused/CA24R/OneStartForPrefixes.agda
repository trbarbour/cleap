{-# OPTIONS --safe --cubical-compatible #-}

-- One unit is paid, so there are two prefixes, and each one starts the solver.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA24R.OneStartForPrefixes where

open import Kics.Base
open import CA23F.Interval using (_to_ ; least ; most)
open import CA23F.Controls using (xy ; both-equal)
open import CA24R.Both
open import CA24R.Controls

accepted : starts (work-by-block 1 [] wants-x) ≡ 1
accepted = refl

refused : starts (work-by-prefix 1 [] wants-x) ≡ 1
refused = refl
