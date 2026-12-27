{-# OPTIONS --safe --cubical-compatible #-}

-- The page of rows 1 and 2 is kept, but they have changed places. Row 0 alone is in order.
-- expect: UnequalTerms
-- because: false != true
module CA25R.KeptIsNotOrder where

open import Kics.Base
open import CA24Q.Controls using (xy ; second)
open import CA25R.Decide using (in-order)

accepted : in-order 2 xy 0 1 [] second 0 1 ≡ true
accepted = refl

refused : in-order 2 xy 0 1 [] second 1 2 ≡ true
refused = refl
