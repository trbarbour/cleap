{-# OPTIONS --safe --cubical-compatible #-}

-- A page that stops inside a halted end isn't sure to stay in one piece: its rows go to 0 and 2. The whole end stays.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA24Q.CutEnd where

open import Kics.Base
open import CA24Q.Refine
open import CA24Q.Controls

accepted : keeps-interval 2 xy 0 [] second 0 4 ≡ true
accepted = refl

refused : keeps-interval 2 xy 0 [] second 0 2 ≡ true
refused = refl
