{-# OPTIONS --safe --cubical-compatible #-}

-- A winner keeps its position among all rows, and not its number among the winners.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA23E.WinnerNumberKept where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23E.Carry
open import CA23E.Wins
open import CA23E.Controls

accepted : carry 3 xyz 1 1 [] late-win 4 ≡ 4
accepted = refl

refused : wins-before 3 xyz 2 [] late-win (carry 3 xyz 1 1 [] late-win 4) ≡ wins-before 3 xyz 1 [] late-win 4
refused = refl
