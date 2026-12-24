{-# OPTIONS --safe --cubical-compatible #-}

-- One lookup for each unit of fuel would leave out the last one, which finds the choice
-- open before the search is cut there. The count with that lookup is accepted.
-- expect: UnequalTerms
-- because: 3 != 1 of type
module CA10C.CutWithoutLookup where

open import Kics.Base
open import CA10C.Examples using (query)
open import CA10C.Formula using (total)

holds : query 6 2 ≡ total 3
holds = refl

fails : query 6 2 ≡ total 2
fails = refl
