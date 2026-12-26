{-# OPTIONS --safe --cubical-compatible #-}

-- After a crossed split the true side must be read from its start.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA23H.StaleOffset where

open import Kics.Base
open import CA14C.Program using (map)
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; three)
open import CA23H.Controls

accepted : map fst (of-three 4 2) ≡ map fst (stale-page 3 xyz 2 [] (tree three) 4 2)
accepted = refl

refused : map fst (of-three 3 2) ≡ map fst (stale-page 3 xyz 2 [] (tree three) 3 2)
refused = refl
