{-# OPTIONS --safe --cubical-compatible #-}

-- At fuel 2 the row is halted, so it has no number among the successes. At fuel 3 it is the last of them.
-- expect: UnequalTerms
-- because: nothing != just 2 of type Maybe Nat
module CA22G.RankOfHalted where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (row ; xyz ; mixed)
open import CA22G.Success

accepted : ranked 3 xyz 3 [] (tree mixed) (row true true true) ≡ just 2
accepted = refl

refused : ranked 3 xyz 2 [] (tree mixed) (row true true true) ≡ just 2
refused = refl
