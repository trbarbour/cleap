{-# OPTIONS --safe --cubical-compatible #-}

-- Eight rows have the positions 0 to 7.
-- expect: UnequalTerms
-- because: nothing != just 8 of type Maybe Nat
module CA23E.PastTheEnd where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23E.Carry
open import CA23E.Wins
open import CA23E.Controls

accepted : carried 3 xyz 1 1 [] (tree three) 7 ≡ just 7
accepted = refl

refused : carried 3 xyz 1 1 [] (tree three) 8 ≡ just 8
refused = refl
