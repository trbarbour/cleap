{-# OPTIONS --safe --cubical-compatible #-}

-- All three successes lie on the true side of the first split. A selector that gives each side half of them finds nothing at 0.
-- expect: UnequalTerms
-- because: nothing != just
module CA22G.EqualHalves where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (row ; xyz ; sevens ; mixed)
open import CA22G.Controls

accepted : by-halves 3 xyz 2 [] (tree sevens) 8 0 ≡ just (row false false false)
accepted = refl

refused : by-halves 3 xyz 3 [] (tree mixed) 3 0 ≡ just (row true false false)
refused = refl
