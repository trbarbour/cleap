{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA35E: a search that reads three of the four conditions finds no cycle. That is no
-- tuple: `shows-right` wants the verdict of the whole search, which is a certificate here. For the
-- neighbour with z = 0 it is a tuple.
-- expect: UnequalTerms
-- because: of type (Verdict 3)
module CA35E.StoppedSearch where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_)
open import CA27F.Union using (Block)
open import CA27F.Exact using (Shows)
open import CA35E.Controls using (x ; y ; z ; three)
open import CA35E.Cycle
open import CA35E.Right using (shows-right)

with-last : Bool → Block 3
with-last b = three (x is false ∷ x ≐ y ∷ y ≐ z ∷ z is b ∷ [])

nothing-found : try 3 (with-last true) ≡ nothing
nothing-found = refl

neighbour : Shows (with-last false) (((tt , false) , false) , false)
neighbour = shows-right (with-last false) _ refl

refused : Shows (with-last true) (((tt , false) , false) , false)
refused = shows-right (with-last true) _ refl
