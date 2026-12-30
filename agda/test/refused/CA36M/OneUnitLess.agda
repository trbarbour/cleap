{-# OPTIONS --safe --cubical-compatible #-}

-- The credit that is enough for the search with answers left, offered to the one that has none left. After two
-- transitions they can't be told apart.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA36M.OneUnitLess where

open import Kics.Base
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ ; from-list)
open import CA35M.Controls using (one-each)
open import CA36M.Closed

opaque
  unfolding more more-counted more-countedᶜ from-list

  enough : come bare list 6 (one-each 3) ≡ 3
  enough = refl

  one-less : come bare list 5 (one-each 3) ≡ 3
  one-less = refl
