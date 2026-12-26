{-# OPTIONS --safe --cubical-compatible #-}

-- With two units both splits below the first one are paid for: y must come before z, and z before y.
-- expect: UnequalTerms
-- because: nothing != just xyz of type Maybe
module CA23J.OppositeDemands where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23J.Choose

accepted : chosen 3 xyz 1 [] (tree three) ≡ just xyz
accepted = refl

refused : chosen 3 xyz 2 [] (tree three) ≡ just xyz
refused = refl
