{-# OPTIONS --safe --cubical-compatible #-}

-- With x paid the block's upper number is still all rows, though no row with x false can win.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA24R.BlockUpperTaken where

open import Kics.Base
open import CA23F.Interval using (_to_ ; least ; most)
open import CA23F.Controls using (xy ; both-equal)
open import CA24R.Both
open import CA24R.Controls

accepted : most (by-prefix 2 xy 1 [] wants-x) ≡ 2
accepted = refl

refused : most (by-block 2 xy 1 [] wants-x) ≡ 2
refused = refl
