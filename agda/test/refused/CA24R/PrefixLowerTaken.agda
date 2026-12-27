{-# OPTIONS --safe --cubical-compatible #-}

-- The prefixes are asked for one row each, and still they count no winner before the end.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA24R.PrefixLowerTaken where

open import Kics.Base
open import CA23F.Interval using (_to_ ; least ; most)
open import CA23F.Controls using (xy ; both-equal)
open import CA24R.Both
open import CA24R.Controls

accepted : least (by-block 2 xy 1 [] wants-x) ≡ 1
accepted = refl

refused : least (by-prefix 2 xy 1 [] wants-x) ≡ 1
refused = refl
