{-# OPTIONS --safe --cubical-compatible #-}

-- With one more unit the row at 5 is at 6. The one at 4 stays.
-- expect: UnequalTerms
-- because: 6 != 5 of type Nat
module CA23E.PositionKept where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23E.Carry
open import CA23E.Wins
open import CA23E.Controls

accepted : carry 3 xyz 1 1 [] (tree three) 4 ≡ 4
accepted = refl

refused : carry 3 xyz 1 1 [] (tree three) 5 ≡ 5
refused = refl
