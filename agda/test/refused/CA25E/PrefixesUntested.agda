{-# OPTIONS --safe --cubical-compatible #-}

-- The block can win, and one of its two prefixes can't.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA25E.PrefixesUntested where

open import Kics.Base
open import CA23F.Interval using (least)
open import CA25E.Prefixes
open import CA25E.Controls

accepted : least (interval 2 xy 1 [] same-bits) ≡ untested 1 same-bits
accepted = refl

refused : least (interval 2 xy 1 [] both-true) ≡ untested 1 both-true
refused = refl
