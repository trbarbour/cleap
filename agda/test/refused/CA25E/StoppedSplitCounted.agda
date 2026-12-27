{-# OPTIONS --safe --cubical-compatible #-}

-- A stopped split is a "yes" in CA22I's walk, and no solution was found for it.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA25E.StoppedSplitCounted where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA23F.Interval using (least)
open import CA25E.Prefixes
open import CA25E.Controls

accepted : least (interval 3 xyz 1 [] choice) ≡ 2
accepted = refl

refused : least (interval 3 xyz 0 [] choice) ≡ 2
refused = refl
