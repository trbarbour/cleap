{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F: for sets that aren't closed the tests refuse the number that all four share. With one more tuple
-- in the pair, so that it is closed, they let it through.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA34F.AnySets where

open import Kics.Base
open import CA33E.Tight using (Regions ; counted)
open import CA34F.Controls
open import CA34F.Filter

accepted : allows (counted closed-pair) (Regions.all closed-pair) ≡ true
accepted = refl

refused : allows (counted open-pair) (Regions.all open-pair) ≡ true
refused = refl
