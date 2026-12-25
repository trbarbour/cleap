{-# OPTIONS --safe --cubical-compatible #-}

-- Two payments look alike to a constant view. Their occurrences have different labels.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA14F.SameLabel where

open import Kics.Base
open import CA14F.Occurrences
open import CA14F.Projected

accepted : constant (2 , 2) ≡ constant (0 , 3)
accepted = refl

refused : seen constant (name 4 3 (2 , 2)) ≡ seen constant (name 4 3 (0 , 3))
refused = refl
