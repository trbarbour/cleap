{-# OPTIONS --safe --cubical-compatible #-}

-- The prefixes' interval reaches down to 0, and the block's one doesn't.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA24R.CrossedInside where

open import Kics.Base
open import CA23F.Interval using (_to_ ; least ; most)
open import CA23F.Controls using (xy ; both-equal)
open import CA24R.Both
open import CA24R.Controls

accepted : together 2 xy 1 [] wants-x ≡ 1 to 2
accepted = refl

refused : by-prefix 2 xy 1 [] wants-x ≡ 1 to 2
refused = refl
