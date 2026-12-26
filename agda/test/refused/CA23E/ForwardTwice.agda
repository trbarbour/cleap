{-# OPTIONS --safe --cubical-compatible #-}

-- The way back is another function. Going forward twice doesn't undo a move.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA23E.ForwardTwice where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23E.Carry
open import CA23E.Wins
open import CA23E.Controls

accepted : carry-back 3 xyz 0 1 [] turned (carry 3 xyz 0 1 [] turned 1) ≡ 1
accepted = refl

refused : carry 3 xyz 0 1 [] turned (carry 3 xyz 0 1 [] turned 1) ≡ 1
refused = refl
