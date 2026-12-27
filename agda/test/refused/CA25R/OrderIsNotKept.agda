{-# OPTIONS --safe --cubical-compatible #-}

-- The rows 0 and 1 are still in order, but one of them has left the page. The whole table is kept.
-- expect: UnequalTerms
-- because: just (1 , 2) != nothing
module CA25R.OrderIsNotKept where

open import Kics.Base
open import CA24Q.Controls using (xy ; second)
open import CA25R.Decide using (leaves)

accepted : leaves 2 xy 0 1 [] second 0 4 ≡ nothing
accepted = refl

refused : leaves 2 xy 0 1 [] second 0 2 ≡ nothing
refused = refl
