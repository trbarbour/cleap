{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N: two routes with the same signs and the same bits of names in a row, but cut in another way. With names just put
-- one behind the other they would have one key, and one place would be lost.
-- expect: UnequalTerms
-- because: false != true
module CA35N.NamesCanBeCut where

open import Kics.Base
open import Kics.Runtime using (sameID)
open import CA35N.Controls using (cut-here ; cut-there)
open import CA35N.Indexed

accepted : sameID (key cut-here) (key cut-here) ≡ true
accepted = refl

refused : sameID (key cut-here) (key cut-there) ≡ true
refused = refl
