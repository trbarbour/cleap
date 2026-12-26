{-# OPTIONS --safe --cubical-compatible #-}

-- Both sides could be counted, but the split isn't paid.
-- expect: UnequalTerms
-- because: 0 != 6 of type Nat
module CA25D.SplitCounted where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA23F.Interval using (_to_)
open import CA25D.Direct
open import CA25D.Controls

accepted : interval 3 xyz 1 [] choice ≡ (6 to 6)
accepted = refl

refused : interval 3 xyz 0 [] choice ≡ (6 to 6)
refused = refl
