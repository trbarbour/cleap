{-# OPTIONS --safe --cubical-compatible #-}

-- The request names z as well, so two prefixes are four winners.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA25E.OutsideForgotten where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA23F.Interval using (least)
open import CA25E.Prefixes
open import CA25E.Controls

accepted : least (interval 2 xy 1 [] same-bits) ≡ feasible-prefixes 2 xy (walk 2 xy 1 [] same-bits)
accepted = refl

refused : least (interval 3 xyz 1 [] same-bits) ≡ feasible-prefixes 3 xyz (walk 3 xyz 1 [] same-bits)
refused = refl
