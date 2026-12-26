{-# OPTIONS --safe --cubical-compatible #-}

-- The branch in the middle has no successful row. The rows on both sides of it are out of order.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA22F.AcrossTheGap where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA22F.Span
open import CA22F.Controls

accepted : ordered? 3 xyz 2 [] middle-in-order ≡ true
accepted = refl

refused : ordered? 3 xyz 2 [] middle-inverted ≡ true
refused = refl
