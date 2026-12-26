{-# OPTIONS --safe --cubical-compatible #-}

-- The tree draws x and then z. The unused y must stand behind both of them.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA23J.UnusedKeyBetween where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; y ; z ; skipping)
open import CA23J.Choose

accepted : Literal 3 (x , z , y , tt) 2 [] (tree skipping)
accepted = refl

refused : Literal 3 (x , y , z , tt) 2 [] (tree skipping)
refused = refl
